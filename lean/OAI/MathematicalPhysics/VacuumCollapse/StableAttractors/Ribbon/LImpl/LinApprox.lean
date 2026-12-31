module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Wave coefficients and paraxial approximation

* Sampling tube points with derivatives. Transverse Taylor subtractions.
* Tame coefficients are still at slow costs by the one-spatial-derivative
  reserve and the cheaper parameter sampler. Principal symbol has that
  estimate without the tame prefactor loss.
* Estimates toward Wave → Ready: axial ODE coefficients.
* Wave paraxial expansion on carriers by transverse Taylor to the orders
  0 (transverse wave terms), 1 (mixed), 2 (phase self-interaction).
  We pair coefficients at relative error `ℓ + ‖xx‖`, then
  combine and spend transverse decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section
open scoped Dominance

section

open Filter Set Box
open scoped Topology

variable {P E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Transverse Taylor -/

def center (x : X 4) := axisPt (axisKey x)

def offset (x : X 4) := ixt 0 (xx x) 0

def radial (x : X 4) (t : ℝ) := ixt (x 0) (t • xx x) (x 3)

def slope (g : X 4 → E) (x : X 4) : E :=
  ∑ i, xx x i • pd (tx i) g (center x)

def curve (g : X 4 → E) (x : X 4) : E :=
  (2 : ℝ)⁻¹ • ∑ i, ∑ j, (xx x i * xx x j) • pd (tx i) (pd (tx j) g) (center x)

/-- Taylor polynomial in transverse directions for n ≤ 2. -/
def poly (g : X 4 → E) (x : X 4) : ℕ → E
  | 0 => g (center x)
  | 1 => g (center x) + slope g x
  | _ => g (center x) + slope g x + curve g x

lemma offset_probe {K : Scale} {D : Box K ι} {x : ℋ (D.E → X 4)} {s : ℋ ℝ}
    (h : K.g.Dom (xx (x D.x)) s) (d : ∀ i, D.D (fun z ↦ x z (tx i)) s) :
    D.S (fun z ↦ offset (x z)) s := by
  refine .pi fun i ↦ ?_
  cases i using tx_cases
  · exact Gauge.Sym.zero
  · simp only [offset, ixt_tx]
    exact (d _).sym (h.clm (Axes.coord _))
  · exact Gauge.Sym.zero

lemma radial_eq (x : X 4) (t : ℝ) : center x + t • offset x = radial x t := by
  ext i
  cases i using tx_cases <;>
    simp [radial, offset, center, axisPt, axisKey, ixt_zero, ixt_tx, ixt_last]

lemma offset_eq (x : X 4) : center x + offset x = x := by
  ext i
  cases i using tx_cases <;>
    simp [offset, center, axisPt, axisKey, ixt_zero, ixt_tx, ixt_last, xx]

private lemma eval_poly (g : X 4 → E) (x : X 4) {n : ℕ} (hn : n ≤ 2) :
    (tape n g (center x)).evalAt (center x) (center x + offset x) = poly g x n := by
  have hz : (htape 0 g (center x)).eval (offset x) = g (center x) :=
    HTape.eval_zero_degree _ _ Fin.elim0
  have hs : (htape 1 g (center x)).eval (offset x) = slope g x := by
    rw [HTape.eval_succ, sum_tx]
    simp [HTape.eval_zero_degree _ _ Fin.elim0, HTape.slice, htape, pds,
      slope, offset, ixt_zero, ixt_tx, ixt_last]
  have hc : (htape 2 g (center x)).eval (offset x) = curve g x := by
    simp only [HTape.eval_succ, sum_tx, HTape.eval_zero_degree _ _ Fin.elim0]
    simp [HTape.slice, htape, pds, curve, smul_smul, one_add_one_eq_two,
      offset, ixt_zero, ixt_tx, ixt_last]
  simp only [Tape.evalAt, add_sub_cancel_left,
    show Axes.repr (X 4) (offset x) = offset x by rfl]
  interval_cases n <;>
    simp [poly, Tape.eval, Fin.sum_univ_succ, hz, hs, hc, add_assoc]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  {T : Test ι} {p : ℋ P}

abbrev root (T : Test ι) (p : ℋ P) (t : ℋ ℝ) := Box.base T.K p (T.w t)

abbrev chart (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (c : ℋ (X 4)) :=
  (root T p (x 3)).more x c

abbrev soft (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) := chart T p x (T.s.slow T.R x)

abbrev spine (T : Test ι) (p : ℋ P) (u : ℋ (ℝ × ℝ)) :=
  (root T p u.2).more u (fun _ ↦ T.R)

/-- Parametrized evaluation `(π,x)`, respecting test-parameter and slow cap costs,
at a tube point. Also allows evaluation of derivatives (price computed by caller). -/
structure Sample (T : Test ι) (p : ℋ P) (D : Box T.K ι)
    (π : ℋ (D.E → P)) (x : ℋ (D.E → X 4)) : Prop where
  v : T.Valid
  inside : T.In (x D.x)
  map : D.Map (root T p (x D.x 3)) π
  d (i : Fin 4) : D.D (fun z ↦ x z i) (T.s.slow T.R (x D.x) i)⁻¹

variable {D : Box T.K ι} {π : ℋ (D.E → P)} {x : ℋ (D.E → X 4)}

namespace Sample
variable (S : Sample T p D π x)
include S

theorem point : Ev (π D.x = p) := S.map.pt

theorem fits : D.Fits x (T.s.slow T.R (x D.x)) := .of_inv S.d

theorem visit : D.Map (soft T p (x D.x)) (fun z ↦ (π z, x z)) :=
  S.map.pair (Ev.all rfl) S.fits

theorem axial : D.Map (spine T p (axisKey (x D.x))) (fun z ↦ (π z, axisKey (x z))) :=
  S.map.pair (Ev.all rfl) (.of_inv (by rintro (_|_); exact S.d 0; exact S.d 3))

theorem at_center : Sample T p D π (fun z ↦ center (x z)) where
  v := S.v
  inside := S.v.axis_in S.inside
  map := S.map
  d i := by
    cases i using tx_cases
    · exact S.d 0
    · simp only [LImpl.center, axisPt, ixt_tx]
      exact .const _
    · exact S.d 3

theorem at_radial {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    Sample T p D π (fun z ↦ radial (x z) t) where
  v := S.v
  map := S.map
  inside := inTube_ixt S.inside.label (by
    evt [ht, S.inside.width] with ht hw
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw) S.inside.time
  d i := by
    cases i using tx_cases
    · exact S.d 0
    · rename_i i
      have kt : T.K.g.Dom t 1 := .of_le (by
        evt [ht]; simpa [abs_of_nonneg ht.1] using ht.2)
      simp only [LImpl.radial, ixt_tx, Pi.smul_apply]
      exact drift_smul (S.d (tx i)) (a := t)
        (t := (T.s.slow T.R (x D.x) (tx i))⁻¹) (by dominance only [kt])
    · exact S.d 3

end Sample

lemma Sample.taylor (S : Sample T p D π x) {n : ℕ} (hn : n ≤ 2)
    {r s : ℋ ℝ} (hv : D.S (fun z ↦ offset (x z)) r)
    {g : ℋ (P → X 4 → E)}
    (cg : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      UCAt ⊤ (Function.uncurry g) (p, radial (x D.x) t))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → ∀ w : List (Fin 4), w.length = n+1 →
      D.S (fun z ↦ pds w (g (π z)) (radial (x z) t)) s) :
    D.S (fun z ↦ g (π z) (x z) - poly (g (π z)) (x z) n) (r^(n+1)*s) := by
  have k := Gauge.sym_taylor (n := n) (f := fun z ↦ g (π z)) (s := s) ?_
    S.at_center.fits.uc hv ?_
  · simp only [eval_poly _ _ hn] at k
    simp only [offset_eq] at k
    exact k
  · intro t ht m _
    evt [S.point, cg t ht m le_top, S.map.fits.uc m le_top] with e hg hπ
    rw [← e, ← radial_eq] at hg
    exact hg.comp (D.x, _) (f := fun z ↦ (π z.1, z.2))
      ((hπ.comp (D.x, _) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  · intro t ht w hw
    simp only [radial_eq]
    exact h t ht w hw

/-! ### Coefficient bounds -/

section
variable (v : T.Valid) {n : ℕ} {g : ℋ (P → X 4 → E)} {A : ℋ (X 4 → ℝ)}
  (hg : T.Tame p n g A)

omit [Fintype ι] in
private lemma cheap_cost (v : T.Valid) (t : ℋ ℝ) (c : ℋ (X 4)) (j : ι ⊕ Fin 4) :
    T.K.g.Dom (Sum.elim (T.cheap.w t) c j) (Sum.elim (T.w t) c j) := by
  cases j
  · dsimp only [Sum.elim_inl, Test.cheap]
    dominance only [v.sep]
  · exact .refl

include v hg

lemma tame_sym {y : ℋ (X 4)} (hy : T.In y)
    (w : List (Fin 4)) (hw : w.length ≤ n) :
    (soft T p y).S (fun z ↦ pds w (g z.1) z.2) (T.s.R0 ^ (0.01:ℝ) * A y) :=
  (hg y hy w hw).cost (cheap_cost v _ _)

/-- With one prederivative to spare, every positive-order derivative saves at least
`R^-0.5`: innermost derivative either parameter (discount) or another prederivative. -/
lemma tame_still {y : ℋ (X 4)} (hy : T.In y)
    (w : List (Fin 4)) (hw : w.length < n) :
    (soft T p y).Still (T.R ^ (-0.5:ℝ))
      (fun z ↦ pds w (g z.1) z.2) (T.s.R0 ^ (0.01:ℝ) * A y) := by
  have h := tame_sym v hg hy w hw.le
  refine ⟨h, .of_pd_after h.uc (l := ⊤) (by simp) ?_⟩
  rintro _ (i|i) hi
  · refine (((hg y hy w hw.le).pd_mask (.inl i) le_top
      (fun _ h => h)).cost (cheap_cost v _ _)).mono ?_
    change T.K.g.Dom (_ * (T.w (y 3) i / T.R ^ (0.5:ℝ))) (_ * T.w (y 3) i)
    dominance only [v.R_pos]
  · refine (((tame_sym v hg hy (i :: w) (by simpa)).mask (Mask.after_le _ hi)).mono
      ?_).congr ?_
    · change T.K.g.Dom _ (_ * T.s.slow T.R y i)
      dominance only [v.sep, v.caps hy.time i]
    · evt [h.uc 1 le_top] with h'
      exact (h'.eventually (by simp)).mono fun _ hz ↦ pd_inr i (hz.differentiableAt (by simp))

end
variable {L : ℋ (P → Lin E)}

namespace Sample
open scoped EvRW
variable (S : Sample T p D π x) (w : T.Wave p L)
include S w

lemma a_jet (i j : Fin 4) (l : List (Fin 4)) (hl : l.length ≤ 3) :
    D.S (fun z ↦ pds l (fun y ↦ (L (π z)).a y i j) (x z))
      (T.s.R0 ^ (0.01:ℝ) * (T.s.par (x D.x) i * T.s.par (x D.x) j)) :=
  S.visit.pull (tame_sym S.v (w.principal.tame i j) S.inside l hl)

lemma b_jet (i : Fin 4) (l : List (Fin 4)) (hl : l.length ≤ 1) :
    D.S (fun z ↦ pds l (fun y ↦ (L (π z)).b y i) (x z))
      (T.s.R0 ^ (0.01:ℝ) * T.s.par (x D.x) i) :=
  S.visit.pull (tame_sym S.v (w.first i) S.inside l hl)

lemma b_sym (i : Fin 4) :
    D.S (fun z ↦ (L (π z)).b (x z) i)
      (T.s.R0 ^ (0.01:ℝ) * T.s.par (x D.x) i) :=
  S.b_jet w i [] (by simp)

lemma c_sym : D.S (fun z ↦ (L (π z)).c (x z)) (T.s.R0 ^ (0.01:ℝ)) :=
  (S.visit.pull (tame_sym S.v w.zeroth S.inside [] (by simp))).mono (by dominance only)

lemma princ (i j : Fin 4) :
    D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (L (π z)).a (x z) i j)
      (T.s.par (x D.x) i * T.s.par (x D.x) j) := by
  apply S.visit.pullStill (f := fun z ↦ (L z.1).a z.2 i j)
  have d := (tame_still S.v (w.principal.tame i j) S.inside [] (by simp)).drift
  exact Still.create d (by dominance only [S.v.sep]) (w.principal.val i j _ S.inside)
    (by dominance only [S.v.sep])

lemma symm : D.Near (fun z ↦ ((L (π z)).a (x z)).Symm) :=
  S.visit.pullNear (w.principal.symm _ S.inside)

lemma aligned : D.Near (fun z ↦ Test.PhaseAligned (L (π z)).a (axisKey (x z))) :=
  S.axial.pullNear (w.principal.aligned _ S.at_center.inside)

lemma denom : D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (L (π z)).a (center (x z)) 3 0) 1 :=
  (S.at_center.princ w 3 0).mono (by change T.K.g.Dom (1 * 1 : ℋ ℝ) 1; dominance only)

lemma lower : T.K.g.Dom (1 : ℋ ℝ) ((L (π D.x)).a (center (x D.x)) 3 0) := by
  evrw [S.point]
  exact w.principal.lower _ S.at_center.inside

lemma nz : D.Near (fun z ↦ (L (π z)).a (center (x z)) 3 0 ≠ 0) := by
  have h : Ev ((L (π D.x)).a (center (x D.x)) 3 0 ≠ 0) := by dominance only [S.lower w]
  evt [h, (S.denom w).sym.uc.continuous] with h c
  exact c.eventually_ne h

lemma inv : D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ ((L (π z)).a (center (x z)) 3 0)⁻¹) 1 :=
  ((S.denom w).inv (by dominance only [S.lower w]) (S.nz w).pt).mono (by dominance only)

lemma a_reg (i j : Fin 4) : D.Near (fun z ↦ CAt 2 (fun y ↦ (L (π z)).a y i j) (x z)) :=
  S.visit.pullNear ((root T p (x D.x 3)).near_slice 2 _
    (tame_sym S.v (w.principal.tame i j) S.inside [] (by simp)).uc)

lemma half_inv : D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (2*(L (π z)).a (center (x z)) 3 0)⁻¹) 1 := by
  simp only [mul_inv_rev]
  exact ((S.inv w).mul (.const_norm ((2:ℝ)⁻¹ : ℋ ℝ))).mono (by dominance only)

lemma a_soft (i j : Fin 4) (l : List (Fin 4)) (hl : l.length < 3) :
    D.Still (T.R ^ (-0.25:ℝ))
      (fun z ↦ pds l (fun y ↦ (L (π z)).a y i j) (x z)) T.s.R0 := by
  have h := S.visit.pullStill (tame_still S.v (w.principal.tame i j) S.inside l hl)
  refine (h.relax (by dominance only [S.v.sep])).mono ?_
  dominance only [S.v.par S.inside.time i, S.v.par S.inside.time j, S.v.sep]

lemma lead_matrices :
    D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (L (π z)).lead.M (axisKey (x z))) T.s.R0 ∧
    D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (L (π z)).lead.L (axisKey (x z))) T.s.R0 ∧
    D.Still (T.R ^ (-0.25:ℝ)) (fun z ↦ (L (π z)).lead.N (axisKey (x z))) T.s.R0 := by
  simp only [Lin.lead, Quad.mkOf, div_eq_mul_inv]
  have h := S.at_center.a_soft w
  have cost : T.K.g.Dom (T.s.R0 * (1:ℝ)) T.s.R0 := by dominance only
  refine ⟨?_, ?_, ?_⟩ <;> refine .pi fun i ↦ .pi fun j ↦ ?_
  · exact ((h _ _ [] (by simp)).mul (S.inv w)).mono cost
  · exact ((h (tx i) 0 [tx j] (by simp)).mul (S.inv w)).mono cost
  · exact ((h 0 0 [tx i, tx j] (by simp)).mul (S.half_inv w)).mono cost

lemma lead_D :
    D.Still (T.R ^ (-0.25:ℝ))
      (fun z ↦ (L (π z)).lead.D (axisKey (x z))) T.s.R0 := by
  have h := S.at_center.visit.pullStill
    (tame_still S.v (w.first 0) S.at_center.inside [] (by simp))
  refine ((S.half_inv w).smul (h.relax (by dominance only [S.v.sep]))).mono ?_
  dominance only [S.v.sep, S.v.par S.at_center.inside.time 0]

lemma lead_symm :
    D.Near (fun z ↦ ((L (π z)).lead.M (axisKey (x z))).Symm ∧
      ((L (π z)).lead.N (axisKey (x z))).Symm) := by
  apply ((S.at_center.symm w).and (S.at_center.a_reg w 0 0)).imp
  evt []
  intro z h
  unfold Lin.lead Quad.mkOf
  dsimp only
  exact ⟨fun i j ↦ congrArg (· / _) (h.1 _ _),
    fun i j ↦ congrArg (· / _) (pd_comm _ _ h.2)⟩

end Sample

lemma spine_sample (v : T.Valid) {u : ℋ (ℝ × ℝ)} (hu : T.In (axisPt u)) :
    Sample T p (spine T p u) (fun z ↦ z.1) (fun z ↦ axisPt z.2) where
  v := v
  inside := hu
  map := (root T p u.2).drop _ _
  d i := by
    have d : (spine T p u).D (fun z ↦ z.2) T.R⁻¹ :=
      (root T p u.2).fresh_d (by intro; dominance only [v.sep])
    cases i using tx_cases
    · exact d.fst
    · simp only [axisPt, ixt_tx]; exact .const _
    · exact d.snd

lemma rayJet (v : T.Valid) {g : ℋ (P → ℝ × ℝ → E)}
    (h : ∀ u : ℋ (ℝ × ℝ), T.In (axisPt u) →
      (spine T p u).Still (T.R ^ (-0.25:ℝ)) (fun z ↦ g z.1 z.2) T.s.R0) :
    T.RayJet p g :=
  ⟨fun u hu ↦ (h u hu).sym.val, fun u hu ↦ (h u hu).drift.mono (by dominance only [v.sep])⟩

/-! ### Paired coefficients -/

namespace Approx

/-- Expanded circle operator coefficients. -/
structure Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : Mat 4
  b : Fin 4 → (E →L[ℝ] E)
  c : E →L[ℝ] E
  mix : X 4
  d : E →L[ℝ] E
  q : ℝ

section
variable (L : Lin E) (x : X 4)

def a (i j : Fin 4) : X 4 → ℝ := fun y ↦ L.a y i j

def full : Form E where
  a := L.a x
  b := L.b x
  c := L.c x
  mix i := L.a x i 0
  d := L.b x 0
  q := L.a x 0 0

def pred : Form E where
  a := ixt 0 (fun i ↦ ixt 0 (fun j ↦ L.a (center x) (tx i) (tx j)) 0) 0
  b := 0
  c := 0
  mix := ixt 0 (fun i ↦ slope (a L (tx i) 0) x) (L.a (center x) 3 0)
  d := L.b (center x) 0
  q := curve (a L 0 0) x

lemma slope_eq (h : L.a (center x) 3 0 ≠ 0) (i : Fin 2) :
    L.a (center x) 3 0 * (L.lead.L (axisKey x)).mv (xx x) i =
      slope (a L (tx i) 0) x := by
  unfold Mat.mv slope
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ * (_ / L.a (center x) 3 0 * _) = _
  rw [← mul_assoc, mul_div_cancel₀ _ h, mul_comm]; rfl

lemma curve_eq (h : L.a (center x) 3 0 ≠ 0) :
    L.a (center x) 3 0 * (L.lead.N (axisKey x)).bil (xx x) (xx x) =
      curve (a L 0 0) x := by
  unfold Mat.bil curve
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change _ * (pd (tx i) (pd (tx j) (a L 0 0)) (center x) /
    (2*L.a (center x) 3 0) * _ * _) = _
  field_simp

lemma transverse_eq (h : L.a (center x) 3 0 ≠ 0) (f : Fin 4 → Fin 4 → E) :
    L.a (center x) 3 0 •
      (∑ i, ∑ j, L.lead.M (axisKey x) i j • f (tx i) (tx j)) =
    ∑ i, ∑ j, (pred L x).a i j • f i j := by
  simp only [pred, sum_tx, ixt_zero, ixt_tx, ixt_last, Pi.zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]
  congr 1
  exact mul_div_cancel₀ _ h

lemma mixed_eq (h : L.a (center x) 3 0 ≠ 0) (w : Fin 4 → E) (v : E) :
    (2 * L.a (center x) 3 0) •
      (w 3 + (∑ i, (L.lead.L (axisKey x)).mv (xx x) i • w (tx i)) +
        L.lead.D (axisKey x) v) =
    (2 : ℝ) • (∑ i, (pred L x).mix i • w i) + (pred L x).d v := by
  rw [smul_add]
  congr 1
  · rw [mul_smul]
    congr 1
    simp only [pred, sum_tx, ixt_zero, ixt_tx, ixt_last, zero_smul, zero_add,
      smul_add, Finset.smul_sum, smul_smul, slope_eq L x h]
    exact add_comm ..
  · exact smul_inv_smul₀ (mul_ne_zero (by norm_num) h) _

end

def Form.minus (F G : Form E) : Form E :=
  ⟨F.a-G.a, F.b-G.b, F.c-G.c, F.mix-G.mix, F.d-G.d, F.q-G.q⟩

section
variable (s : Span) (f : X 4 × ℝ → E) (z : X 4 × ℝ)

def Form.apply (F : Form E) : E :=
  let g := pd (.inr ()) f
  (∑ i, ∑ j, F.a i j • pd (.inl i) (pd (.inl j) f) z) +
    ((∑ i, F.b i (pd (.inl i) f z)) + F.c (f z)) +
    s.lam⁻¹ • ((2 : ℝ) • (∑ i, F.mix i • pd (.inl i) g z) + F.d (g z)) +
    (F.q / s.lam^2) • pd (.inr ()) g z

lemma Form.minus_apply (F G : Form E) :
    (F.minus G).apply s f z = F.apply s f z - G.apply s f z := by
  simp only [apply, minus, Pi.sub_apply, sub_apply, sub_div, sub_smul,
    smul_sub, Finset.sum_sub_distrib, sub_add_sub_comm]

lemma full_apply (L : Lin E) (hf : CAt 2 f z) (hs : (L.a z.1).Symm) :
    L.circle s f z = (full L z.1).apply s f z :=
  L.circle_eq s hf hs

lemma pred_apply (L : Lin E) (h : L.a (center z.1) 3 0 ≠ 0) :
    L.lead.apply s f z = (pred L z.1).apply s f z := by
  simp only [Lead.apply, Form.apply]
  rw [show L.lead.a (axisKey z.1) = L.a (center z.1) 3 0 by rfl,
      transverse_eq L z.1 h (fun i j ↦ pd (.inl i) (pd (.inl j) f) z),
      curve_eq L z.1 h, div_eq_inv_mul, mul_smul,
      mixed_eq L z.1 h (fun i ↦ pd (.inl i) (pd (.inr ()) f) z), add_comm (_⁻¹ • _)]
  simp [pred]

end

/-- Price normalized to derivative costs, including the phase rate. -/
structure Control (T : Test ι) (D : Box T.K ι) (F : ℋ (D.E → Form E)) (bnd : ℋ ℝ) :
    Prop where
  a (i j) : D.S (fun z ↦ (F z).a i j) (bnd / T.s.core T.R i / T.s.core T.R j)
  b (i) : D.S (fun z ↦ (F z).b i) (bnd / T.s.core T.R i)
  c : D.S (fun z ↦ (F z).c) bnd
  mix (i) : D.S (fun z ↦ (F z).mix i) (bnd * T.s.lam / T.s.core T.R i)
  d : D.S (fun z ↦ (F z).d) (bnd * T.s.lam)
  q : D.S (fun z ↦ (F z).q) (bnd * T.s.lam^2)

abbrev angChart (T : Test ι) (p : ℋ P) (z : ℋ (X 4 × ℝ)) :=
  (root T p (z.1 3)).more z (Test.ang (T.s.core T.R))

section
variable {z : ℋ (X 4 × ℝ)} {f : ℋ (P → X 4 × ℝ → E)} {s : ℋ ℝ}

lemma ang_pd
    (h : (angChart T p z).S (fun y ↦ f y.1 y.2) s) (i : Fin 4) :
    (angChart T p z).S (fun y ↦ pd (.inl i) (f y.1) y.2) (s * T.s.core T.R i) :=
  h.pd_fiber (.inl i) le_top

lemma ang_phase
    (h : (angChart T p z).S (fun y ↦ f y.1 y.2) s) :
    (angChart T p z).S (fun y ↦ pd (.inr ()) (f y.1) y.2) s :=
  (h.pd_fiber (.inr ()) le_top).mono (by change T.K.g.Dom (s*1) s; dominance only)

lemma Control.apply {F : ℋ (P × (X 4 × ℝ) → Form E)} {bnd : ℋ ℝ}
    (h : Control T (angChart T p z) F bnd)
    (g : (angChart T p z).S (fun y ↦ f y.1 y.2) s) :
    (angChart T p z).S (fun y ↦ (F y).apply T.s (f y.1) y.2) (bnd * s) := by
  let f' : ℋ (P → X 4 × ℝ → E) := fun v ↦ pd (.inr ()) (f v)
  have g' := ang_phase g
  let D := angChart T p z
  have mix : D.S (fun y ↦ ∑ i, (F y).mix i • pd (.inl i) (f' y.1) y.2)
      ((bnd * T.s.lam) * s) :=
    .sum _ fun i _ ↦ ((h.mix i).smul (ang_pd (f := f') g' i)).mono (by dominance only)
  simp only [Form.apply]
  refine .add (.add (.add ?_ (.add ?_ (h.c.eval g))) ?_) ?_
  · refine .sum _ fun i _ ↦ .sum _ fun j _ ↦ ?_
    refine ((h.a i j).smul (ang_pd (f := fun v ↦ pd (.inl j) (f v))
      (ang_pd (f := f) g j) i)).mono ?_
    dominance only
  · exact .sum _ fun i _ ↦ ((h.b i).eval (ang_pd g i)).mono (by dominance only)
  · have const : D.S (fun _ ↦ T.s.lam⁻¹) T.s.lam⁻¹ := .const .refl
    exact (const.smul ((((Gauge.Sym.fixed (2:ℝ)).smul mix).mono
      (by dominance only)).add (h.d.eval g'))).mono (by dominance only)
  · simp only [div_eq_mul_inv]
    have const : D.S (fun _ ↦ (T.s.lam^2)⁻¹) (T.s.lam^2)⁻¹ := .const .refl
    exact ((h.q.mul const).smul (ang_phase (f := f') g')).mono (by dominance only)

end

end Approx

/-! ### Taylor errors -/

open Approx

namespace Sample
variable (S : Sample T p D π x) (w : T.Wave p L)
include S w

lemma a_bound (i j : Fin 4) : D.S (fun z ↦ (L (π z)).a (x z) i j) T.s.R0 :=
  (S.a_soft w i j [] (by simp)).sym

lemma b_bound (i : Fin 4) : D.S (fun z ↦ (L (π z)).b (x z) i) T.s.R0 :=
  (S.b_sym w i).mono (by dominance only [S.v.sep, S.v.par S.inside.time i])

variable {r : ℋ ℝ} (hv : D.S (fun z ↦ offset (x z)) r)
include hv

lemma a_taylor (i j : Fin 4) {n : ℕ} (hn : n ≤ 2) :
    D.S (fun z ↦ (L (π z)).a (x z) i j -
      poly (a (L (π z)) i j) (x z) n) (r^(n+1)*T.s.R0) := by
  apply S.taylor hn hv (g := fun q ↦ a (L q) i j)
  · exact fun _ ht ↦ (w.principal.tame i j _ (S.at_radial ht).inside [] (by simp)).uc
  · intro t ht l hl
    have h := S.at_radial ht
    exact (h.a_jet w i j l (by omega)).mono
      (by dominance only [S.v.sep, S.v.par h.inside.time i, S.v.par h.inside.time j])

lemma b_taylor :
    D.S (fun z ↦ (L (π z)).b (x z) 0 - (L (π z)).b (center (x z)) 0)
      (r^1*T.s.R0) := by
  refine S.taylor (n := 0) (by decide) hv (g := fun q y ↦ (L q).b y 0) ?_ ?_
  · exact fun _ ht ↦ (w.first 0 _ (S.at_radial ht).inside [] (by simp)).uc
  · intro t ht l hl
    have h := S.at_radial ht
    exact (h.b_jet w 0 l (by omega)).mono (by dominance only [S.v.sep, S.v.par h.inside.time 0])

lemma a_const (i j : Fin 4) :
    D.S (fun z ↦ (L (π z)).a (x z) i j - (L (π z)).a (center (x z)) i j)
      (r^1*T.s.R0) :=
  S.a_taylor w hv i j (n := 0) (by decide)

lemma mixed_linear (i : Fin 2) : D.S (fun z ↦ (L (π z)).a (x z) (tx i) 0) (r^1*T.s.R0) := by
  apply (S.a_const w hv (tx i) 0).congr
  evt [S.aligned w] with h
  filter_upwards [h] with z h
  rw [center, h.2.2, sub_zero]

lemma mixed_err (i : Fin 2) :
    D.S (fun z ↦ (L (π z)).a (x z) (tx i) 0 -
      slope (a (L (π z)) (tx i) 0) (x z)) (r^2*T.s.R0) := by
  apply (S.a_taylor w hv (tx i) 0 (n := 1) (by decide)).congr
  evt [S.aligned w] with h
  filter_upwards [h] with z h
  simp only [poly, a, center, h.2.2, zero_add]

lemma quadratic : D.S (fun z ↦ (L (π z)).a (x z) 0 0) (r^2*T.s.R0) := by
  apply (S.a_taylor w hv 0 0 (n := 1) (by decide)).congr
  evt [S.aligned w] with h
  filter_upwards [h] with z h
  unfold a
  simp [poly, slope, center, h.1, h.2.1]

lemma quadratic_err :
    D.S (fun z ↦ (L (π z)).a (x z) 0 0 -
      curve (a (L (π z)) 0 0) (x z)) (r^3*T.s.R0) := by
  apply (S.a_taylor w hv 0 0 (n := 2) (by decide)).congr
  evt [S.aligned w] with h
  filter_upwards [h] with z h
  unfold a
  simp [poly, slope, center, h.1, h.2.1]

variable (hr : T.K.g.Dom T.s.ℓ r)
include hr

lemma full_bound :
    Control T D (fun z ↦ full (L (π z)) (x z)) (T.R^4 * r^2 / T.s.ℓ^4) where
  a i j := (S.a_bound w i j).mono (by dominance only [S.v.sep, hr, S.v.core i, S.v.core j])
  b i := (S.b_bound w i).mono (by dominance only [S.v.sep, hr, S.v.core i])
  c := (S.c_sym w).mono (by dominance only [S.v.sep, hr])
  d := (S.b_bound w 0).mono (by unfold Span.lam; dominance only [S.v.sep, hr])
  q := (S.quadratic w hv).mono (by unfold Span.lam; dominance only [S.v.sep])
  mix i := by
    unfold Span.lam Span.core
    cases i using tx_cases
    · simp only [ixt_zero]
      exact (S.a_bound w 0 0).mono (by dominance only [S.v.sep, hr])
    · simp only [ixt_tx]
      exact (S.mixed_linear w hv _).mono (by dominance only [S.v.sep, hr])
    · simp only [ixt_last]
      exact (S.a_bound w 3 0).mono (by dominance only [S.v.sep, hr])

lemma error_principal (i j : Fin 4) :
    D.S (fun z ↦ (L (π z)).a (x z) i j - (pred (L (π z)) (x z)).a i j)
      (T.R^4 * r^3 / T.s.ℓ^4 / T.s.core T.R i / T.s.core T.R j) := by
  cases i using tx_cases with
  | tx i =>
    cases j using tx_cases
    · simp only [Span.core, pred, ixt_tx, ixt_zero, sub_zero]
      exact (S.a_bound w (tx i) 0).mono (by dominance only [S.v.sep, hr])
    · simp only [Span.core, pred, ixt_tx]
      exact (S.a_const w hv _ _).mono (by dominance only [S.v.sep, hr])
    · simp only [Span.core, pred, ixt_tx, ixt_last, sub_zero]
      exact (S.a_bound w (tx i) 3).mono (by dominance only [S.v.sep, hr])
  | zero =>
    simp only [pred, ixt_zero, Pi.zero_apply, sub_zero]
    apply (S.a_bound w 0 j).mono
    change T.K.g.Dom _ (_ / T.R / _)
    dominance only [S.v.sep, hr, S.v.core j]
  | last =>
    simp only [pred, ixt_last, Pi.zero_apply, sub_zero]
    apply (S.a_bound w 3 j).mono
    change T.K.g.Dom _ (_ / T.R / _)
    dominance only [S.v.sep, hr, S.v.core j]

lemma error_bound :
    Control T D
      (fun z ↦ (full (L (π z)) (x z)).minus (pred (L (π z)) (x z)))
      (T.R^4 * r^3 / T.s.ℓ^4) where
  a := S.error_principal w hv hr
  b i := by
    simp only [Approx.Form.minus, full, pred, sub_zero]
    exact (S.b_bound w i).mono (by dominance only [S.v.sep, hr, S.v.core i])
  c := by
    simp only [Approx.Form.minus, full, pred, sub_zero]
    exact (S.c_sym w).mono (by dominance only [S.v.sep, hr])
  d := (S.b_taylor w hv).mono (by unfold Span.lam; dominance only [S.v.sep, hr])
  q := (S.quadratic_err w hv).mono (by unfold Span.lam; dominance only [S.v.sep])
  mix i := by
    simp only [Approx.Form.minus, full, pred, Pi.sub_apply, Span.core, Span.lam]
    cases i using tx_cases
    · simp only [ixt_zero, sub_zero]
      exact (S.quadratic w hv).mono (by dominance only [S.v.sep, hr])
    · simp only [ixt_tx]
      exact (S.mixed_err w hv _).mono (by dominance only [S.v.sep, hr])
    · simp only [ixt_last]
      exact (S.a_const w hv 3 0).mono (by dominance only [S.v.sep, hr])

end Sample

namespace Approx

variable (v : T.Valid) {x : ℋ (X 4)} (hx : T.In x) (ψ : ℋ ℝ)

/-- Effective core radius (for the Taylor estimates at x). -/
def rad (s : Span) (x : X 4) := s.ℓ + ‖xx x‖

include v

omit [Fintype ι] in
lemma rad_lo : T.K.g.Dom T.s.ℓ (rad T.s x) := by
  unfold rad
  dominance only [v.sep]

omit [Fintype ι] in
lemma rad_hi : T.K.g.Dom (rad T.s x * T.s.rh x) (T.s.ℓ*T.R) := by
  unfold rad Span.rh
  dominance only [v.sep]

lemma ang_coord (i : Fin 4) : (angChart T p (x, ψ)).D (fun z ↦ z.2.1 i) (T.s.core T.R i)⁻¹ :=
  (root T p (x 3)).fresh_coord (Sum.inl i) (by
    simp only [Test.ang, Sum.elim_inl]
    dominance only [v.core i])

lemma offset_sym : (angChart T p (x, ψ)).S (fun z ↦ offset z.2.1) (rad T.s x) := by
  refine offset_probe (D := angChart T p (x, ψ)) (x := fun z ↦ z.2.1) ?_ fun i ↦ ?_
  · change T.K.g.Dom (xx x) (T.s.ℓ + ‖xx x‖)
    dominance only [v.ℓ_pos]
  · have d := ang_coord (p := p) (x := x) v ψ (tx i)
    simp only [Span.core, ixt_tx, inv_inv] at d
    exact d.mono (rad_lo v)

include hx in
lemma ang_sample :
    Sample T p (angChart T p (x, ψ)) (fun z ↦ z.1) (fun z ↦ z.2.1) where
  v := v
  inside := hx
  map := (root T p (x 3)).drop _ _
  d i := (ang_coord v ψ i).mono (by
    change T.K.g.Dom _ (T.s.slow T.R x i)⁻¹
    dominance only [v.caps hx.time i])

end Approx

end

/-! ### Two-derivative probes -/

open Box Filter

variable {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]

omit [Fintype ι] in
theorem marker {κ μ : Type} (w : List ((ι ⊕ κ) ⊕ μ)) :
    w ∈ Mask.simple.left.pairMask (Mask.limit 2) ↔
    w ∈ Labels.via (Sum.elim (Sum.elim (fun i ↦ some (.inl i)) (fun _ ↦ none))
      (fun _ ↦ some (.inr ()))) := by
  change (w ∈ Mask.simple.left.left ∧ w ∈ (Mask.limit 2).right) ↔ _
  rw [memLabels]
  simp only [Mask.left, Mask.right, Mask.mem_via, List.filterMap_filterMap, Mask.mem_limit]
  -- Forget which reserve axis; only their count matters.
  rw [← List.length_map (f := fun _ ↦ ()), List.map_filterMap]
  apply iff_of_eq
  congr 1
  · congr 2; funext a; rcases a with (_|_)|_ <;> rfl
  · congr 3; funext a; rcases a with (_|_)|_ <;> rfl

/-- Adjoin directions used at most twice. Used in Edge to probe the dependence of
symbols/kernels on coefficients, differentiating once/twice at a cheaper cost. -/
abbrev seat (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (c : ℋ (X 4))
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {κ : Type} [Axes Y κ] [Fintype κ] (d : ℋ (κ → ℝ)) : Box T.K ι :=
  { (chart T p x c).more (0 : ℋ Y) d with
    lab := Sum.elim (chart T p x c).lab (fun _ ↦ some (.inr ()))
    mask := (chart T p x c).mask.pairMask (Mask.limit 2)
    tagged := Mask.ext marker }

variable (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (c : ℋ (X 4))

section
variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {κ : Type} [Axes Y κ] [Fintype κ] (d : ℋ (κ → ℝ))

lemma seat_insert :
    (chart T p x c).Map (seat T p x c Y d) (fun z ↦ (z, 0)) where
  pt := Ev.all rfl
  fits := ((chart T p x c).insert (0 : ℋ Y) d).fits
  tied := .prodMk .id (Gauge.Tied.linear 0 (by simp))

lemma seat_drop :
    (seat T p x c Y d).Map (chart T p x c) (fun z ↦ z.1) where
  pt := Ev.all rfl
  fits := Gauge.Fits.fst_proj
  tied := .fst

lemma seat_coord {s : ℋ ℝ} (i : κ) (h : T.K.g.Dom (1 : ℋ ℝ) (s*d i)) :
    (seat T p x c Y d).D (fun z ↦ Axes.coord i z.2) s :=
  Gauge.Drift.coord_self (Sum.inr i) h

lemma seat_pay {c' : ℋ (X 4)} (h : ∀ i, T.K.g.Dom (c i) (c' i)) :
    (seat T p x c' Y d).Map (seat T p x c Y d) (fun z ↦ z) :=
  (seat T p x c Y d).pay _ (by
    rintro ((i|i)|i)
    · exact .refl
    · exact h i
    · exact .refl)

variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {ν : Type} [Axes Z ν] [Fintype ν] (k : ℋ (ν → ℝ))

lemma seat_fst :
    (seat T p x c (Y × Z) (Sum.elim d k)).Map (seat T p x c Y d)
      (fun z ↦ (z.1, z.2.1)) where
  pt := Ev.all rfl
  fits := .prodMk .fst_proj <| Gauge.Fits.fst_proj.comp .snd_proj
  tied := .prodMk .fst <| Gauge.Tied.linear
    ((ContinuousLinearMap.fst ℝ Y Z).comp (.snd ℝ (P × X 4) _)) (by
      rintro (i | i) j _ h
      · simp
      · exact (h rfl).elim)

end

lemma soft_sample (v : T.Valid) (hx : T.In x) :
    Sample T p (soft T p x) (fun z ↦ z.1) (fun z ↦ z.2) where
  v := v
  inside := hx
  map := (root T p (x 3)).drop _ _
  d i := (root T p (x 3)).fresh_coord i (by
    change T.K.g.Dom _ ((T.s.slow T.R x i)⁻¹ * _)
    dominance only [v.caps hx.time i])

/-- Sampling the shifted coefficient point. -/
abbrev knob := seat T p x (T.s.slow T.R x) (X 4) (fun _ ↦ √T.s.R0)

variable {T p x}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℋ (P → Lin E)}

lemma knob_d (v : T.Valid) (hx : T.In x) : (knob T p x).D (fun z ↦ z.1.2 + z.2) 1 := by
  let d : ℋ (X 4) := fun _ ↦ √T.s.R0
  have h := soft_sample T p x v hx
  refine .add (.pi fun i ↦ (seat_drop T p x _ _ d).pullD (f := fun z ↦ z.2 i) ?_) (.pi fun i ↦ ?_)
  · exact (h.d i).mono (by
      change T.K.g.Dom (T.s.slow T.R x i)⁻¹ _
      dominance only [v.caps hx.time i, v.sep])
  · exact seat_coord T p x _ _ _ i (by dominance only [v.sep])

lemma knob_shift (w : T.Wave p L) (v : T.Valid) (hx : T.In x) (i j : Fin 4) :
    (knob T p x).S (fun z ↦ (L z.1.1).a (z.1.2 + z.2) i j)
      (T.s.par x i * T.s.par x j) := by
  have s := soft_sample T p x v hx
  refine (Gauge.sym_prederiv_iff (f := fun q y ↦ (L q).a y i j)).mpr (fun l hl ↦ ?_)
  cases l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact (s.princ w i j).sym
  | cons k l =>
    have n := Mask.mem_limit.mp hl
    apply (s.a_jet w i j (k :: l) (by omega)).mono
    simp only [List.map_cons, List.map_const', List.prod_cons, List.prod_replicate]
    dominance +defeq only [v.sep]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl
