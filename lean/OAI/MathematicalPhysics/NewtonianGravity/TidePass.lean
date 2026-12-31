module

public import OAI.MathematicalPhysics.NewtonianGravity.Tide
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.FlowPhys
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.Y.Flow
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Passages in a tidal system

* Conservation of the coefficient δ of the tidal term; change of its
  conjugate momentum as an integral.
* Exact decoupling at δ = 0 or U = 0 (valid through contacts).
  The clearance condition, when needed, is expressed directly in terms
  of the isolated trajectories; so too is the integral.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set
open scoped FastNormed

/-! ### Ordinary-locus verification along a regularized passage -/

namespace RegSys.PassOrd

variable {ι Z : Type} {d : ℕ} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {x z : Z} {t r : ℝ}

lemma flowPhys_zero (hp : R.PassOrd x z t) : R.flowPhys 0 x = x := by
  rw [flowPhys, flow_zero hp.pass.good_left, phys_ofOrd hp.left_mem]

variable [FiniteDimensional ℝ Z]

local notation "I" => uIcc 0 t
local notation:max "γ " u:arg => R.flowPhys u x

private lemma arcPath (hp : R.PassOrd x z t) (h : R.Valid) :
    R.Arc (R.H x) (fun u => R.flow (R.H x) u (R.ofOrd x)) I :=
  (h.arc_flow _ _).mono (uIcc_subset_times hp.pass.mem_times)

lemma deriv_phys (hp : R.PassOrd x z t) (h : R.Valid) (hr : r ∈ I)
    (ho : γ r ∈ R.ordinary) :
    HasDerivWithinAt (fun u => γ u) (R.vec (γ r)) I r :=
  (hp.arcPath h).hasDerivWithinAt_phys hr ((((hp.arcPath h).good hr).ordinary_phys h).mp ho)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma primitive_deriv {g : ℝ → B} (hc : ContinuousOn g I) (hr : r ∈ I) :
    HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, g v) (g r) I r := by
  let f : ℝ → B := fun v => g (projIcc (0 ⊓ t) (0 ⊔ t) inf_le_sup v)
  have hf : Continuous f := hc.domRestrict.comp continuous_projIcc
  have he : EqOn g f I := fun v hv => by dsimp [f]; rw [projIcc_of_mem _ hv]
  rw [he hr]
  refine (hf.integral_hasStrictDerivAt 0 r).hasDerivAt.hasDerivWithinAt.congr_of_mem ?_ hr
  exact fun v hv => intervalIntegral.integral_congr (he.mono (uIcc_subset_uIcc_left hv))

/-- Integrate an observable equation even when only verified off contacts. The continuous
observable minus the primitive is constant by the isolated-exceptions theorem. -/
lemma integrate (hp : R.PassOrd x z t) (h : R.Valid) {f g : ℝ → B}
    (hc : ContinuousOn f I) (hg : ContinuousOn g I)
    (hd : ∀ u ∈ I, γ u ∈ R.ordinary → HasDerivWithinAt f (g u) I u)
    (hr : r ∈ I) :
    f r = f 0 + ∫ v in (0 : ℝ)..r, g v := by
  have a := hp.arcPath h
  rw [← sub_eq_iff_eq_add, a.eq_of_deriv_zero ordConnected_uIcc
    (k := fun u => f u - ∫ v in (0 : ℝ)..u, g v) _ _ hr left_mem_uIcc]
  · simp
  · exact hc.sub (fun u hu => (primitive_deriv hg hu).continuousWithinAt)
  · intro u hu ho
    rw [← sub_self (g u)]
    exact (hd u hu (((a.good hu).ordinary_phys h).mpr ho)).sub (primitive_deriv hg hu)

lemma fill (hp : R.PassOrd x z t) (h : R.Valid) {f g : ℝ → B}
    (hc : ContinuousOn f I) (hg : ContinuousOn g I)
    (hd : ∀ u ∈ I, γ u ∈ R.ordinary → HasDerivWithinAt f (g u) I u)
    (hr : r ∈ I) :
    HasDerivWithinAt f (g r) I r :=
  ((primitive_deriv hg hr).const_add (f 0)).congr_of_mem
    (fun _ => hp.integrate h hc hg hd) hr

private lemma interval_mul (a : ℝ) : MapsTo (a * ·) I (uIcc 0 (a * t)) := by
  rw [mapsTo_iff_image_subset, image_const_mul_uIcc, mul_zero]

private lemma unit_mul (a : ℝ) : MapsTo (a * ·) (Icc 0 1) (uIcc 0 a) := by
  simpa using interval_mul (t := 1) a

private lemma follow (hp : R.PassOrd x z t) (h : R.Valid) {X : VF B} {f : ℝ → B} {e : ℝ}
    (hc : ContinuousOn f I) (hm : MapsTo f I X.dom)
    (hd : ∀ u ∈ I, γ u ∈ R.ordinary → HasDerivWithinAt f (e • X.vec (f u)) I u)
    (hr : r ∈ I) :
    e * r ∈ X.times (f 0) ∧ X.flow (e * r) (f 0) = f r := by
  have hg : ContinuousOn (fun u => e • X.vec (f u)) I :=
    fun u hu => ((X.contDiffAt_vec (hm hu)).continuousAt.comp_continuousWithinAt
      (hc u hu)).const_smul _
  have hI := (unit_mul r).mono_right (uIcc_subset_uIcc_left hr)
  conv => rhs; rhs; rw [← mul_one r]
  refine X.flow_of_unit (f := fun u => f (r * u)) (hm.comp hI) ?_ (by rw [mul_zero])
  intro u hu
  have d : HasDerivWithinAt (r * ·) r (Icc 0 1) u := by
    simpa using ((hasDerivAt_id' u).const_mul r).hasDerivWithinAt (s := Icc 0 1)
  rw [mul_comm e r, mul_smul]
  exact (hp.fill h hc hg hd (hI hu)).scomp u d hI

/-- Criterion to map a passage (and intermediate physical readouts).
Dynamics and energy need only be verified on the ordinary locus. -/
lemma map_phys (hp : R.PassOrd x z t)
    {κ W : Type} [Fintype κ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {S : RegSys κ d W}
    {ρ : ι → κ} {f : ℝ → Z → W}
    (hf : ∀ u ∈ I, R.ModeMap S ρ 1 1 (f u))
    (hc : ContinuousOn (fun z : ℝ × Z => f z.1 z.2) {z | z.1 ∈ I})
    (hclear : ∀ u ∈ I, S.ClearFor ρ (f u (γ u)))
    (he : ∀ u ∈ I, γ u ∈ R.ordinary → S.H (f u (γ u)) = S.H (f 0 x))
    (hd : ∀ u ∈ I, γ u ∈ R.ordinary →
      HasDerivWithinAt (fun v => f v (γ v)) (S.vec (f u (γ u))) I u) :
    S.PassOrd (f 0 x) (f t z) t ∧
      ∀ u ∈ I, S.flowPhys u (f 0 x) = f u (γ u) := by
  have hf₀ := hf 0 left_mem_uIcc
  have hv := hf₀.source
  let p u := R.flow (R.H x) u (R.ofOrd x)
  have a : R.Arc _ p I := hp.arcPath hv
  have hp₀ : p 0 = R.ofOrd x := flow_zero hp.pass.good_left
  have hr {u} (ho : (p u).Ordinary) : (p u).read none = γ u :=
    (phys_of_ordinary _ ho).symm
  have hg r (hr' : r ∈ I) :
      S.Pass (S.H (f 0 x)) (S.ofOrd (f 0 x)) (R.push S ρ 1 (f r) (p r)) r := by
    rw [← push_ofOrd R S ρ 1 (f 0) hp.left_mem, ← hp₀]
    conv => rhs; rw [← sub_zero r, ← one_mul (r - 0)]
    refine pass_push_of_arc a ordConnected_uIcc hf hc one_ne_zero hclear ?_ ?_
      left_mem_uIcc hr'
    · intro u hu ho
      rw [hr ho]
      exact he u hu (((a.good hu).ordinary_phys hv).mpr ho)
    · intro u hu ho
      rw [hr ho, one_smul]
      refine (hd u hu (((a.good hu).ordinary_phys hv).mpr ho)).congr_of_eventuallyEq_of_mem ?_ hu
      filter_upwards [(a.continuous u hu).eventually
        (RegPoint.isOpen_ordinary.eventually_mem ho)] with v hv'
      rw [hr hv']
  constructor
  · have ha := hclear 0 left_mem_uIcc
    have hb := hclear t right_mem_uIcc
    rw [hp.flowPhys_zero] at ha
    rw [hp.flowPhys_eq hv] at hb
    refine ⟨hf₀.ordinary hp.left_mem ha, (hf _ right_mem_uIcc).ordinary hp.right_mem hb, ?_⟩
    have hp₁ : p t = R.ofOrd z := hp.pass.flow hv
    rw [← push_ofOrd R S ρ 1 (f t) hp.right_mem, ← hp₁]
    exact hg t right_mem_uIcc
  · intro u hu
    rw [flowPhys, (hg u hu).flow hf₀.target]
    exact (hf u hu).phys_push (a.good hu) (hclear u hu)

omit [FiniteDimensional ℝ Z] [Fintype ι] in
private lemma modeMap_id {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : RegSys ι d W} {f : Z → W}
    (hv : R.Valid) (hs : S.Valid) (hk : S.k = R.k)
    (he : ∀ i x v, f (R.put i x v) = S.put i (f x) v) :
    R.ModeMap S id 1 1 f where
  source := hv
  target := hs
  inj := Function.injective_id
  pos := zero_lt_one
  ne := one_ne_zero
  k i := by simp [hk]
  put i := ⟨1, fun _ => rfl, fun z q p => by rw [one_smul, one_smul, he]; rfl⟩

omit [FiniteDimensional ℝ Z] [Fintype ι] in
private lemma clear_id (hx : x ∈ R.dom) : R.ClearFor id x :=
  ⟨hx, fun i h => (h ⟨i, rfl⟩).elim⟩

end RegSys.PassOrd
namespace StickIdx.Tidal

section

variable {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable [NormedAddCommGroup C] [NormedSpace ℝ C]
variable {f : ℝ → B × C} {D : Set ℝ} {r : ℝ} {v : B × C}

lemma dfst (hd : HasDerivWithinAt f v D r) :
    HasDerivWithinAt (fun u => (f u).1) v.1 D r :=
  (ContinuousLinearMap.fst ℝ B C).hasFDerivAt.comp_hasDerivWithinAt _ hd

lemma dsnd (hd : HasDerivWithinAt f v D r) :
    HasDerivWithinAt (fun u => (f u).2) v.2 D r :=
  (ContinuousLinearMap.snd ℝ B C).hasFDerivAt.comp_hasDerivWithinAt _ hd

end

open scoped FastBox FastBoxCLM FastCoord

open RegSys

variable {ι κ α : Type} {d : ℕ} [Fintype κ]
variable {I : StickIdx ι κ} {m : Mass ι} {ε : ℝ} {U : V d →L[ℝ] V d}
variable {S : RegSys α d (Triple.Pt d)} {pos : Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : RegSys α d (TidePt κ d)}

variable [Fintype α]
variable (h : I.Tidal m ε U S pos T) {x z : TidePt κ d} {t : ℝ}
include h

/-! ### The extra pair -/

local notation "J" => uIcc 0 t
local notation:max "γ " r:arg => T.flowPhys r x

lemma clear_flowPhys (hp : T.PassOrd x z t) {r} (hr : r ∈ J) :
    I.Clear U (pos (γ r).1.1.1) (γ r).1.2 :=
  (h.dom.mp (hp.flowPhys_mem h.valid hr)).2

lemma continuousOn_soft (hp : T.PassOrd x z t) :
    ContinuousOn (fun r => ((γ r).1.1.1, (γ r).1.2, (γ r).2)) J :=
  hp.continuousOn_flowPhys h.valid (g := fun w => (w.1.1.1, w.1.2, w.2))
    (fun i w v => by simp [h.inj_apply, h.horizontal]) (by fun_prop)

lemma delta_flowPhys (hp : T.PassOrd x z t) {r} (hr : r ∈ J) :
    (γ r).2.1 = x.2.1 := by
  have e := hp.integrate h.valid (h.continuousOn_soft hp).snd.snd.fst
    (g := fun _ => 0) continuousOn_const (fun u hu ho => by
      have d := dfst (dsnd (hp.deriv_phys h.valid hu ho))
      rw [h.vec_snd ho] at d
      exact d) hr
  simpa only [hp.flowPhys_zero, intervalIntegral.integral_zero, add_zero] using e

lemma delta_eq (hp : T.PassOrd x z t) : z.2.1 = x.2.1 := by
  rw [← hp.flowPhys_eq h.valid]; exact h.delta_flowPhys hp right_mem_uIcc

omit h in
private lemma continuousOn_R_aux {w : ℝ → Triple.Q d} {y : ℝ → Y κ d}
    (hw : ContinuousOn w J) (hy : ContinuousOn y J)
    (hc : ∀ r ∈ J, I.Clear U (pos (w r)) (y r)) :
    ContinuousOn (fun r => I.R m U (pos (w r)) (y r)) J := by
  let := Fintype.ofEquiv _ I.lab
  intro r hr
  exact ((I.ncAt_R m (hc r hr)).analyticAt.continuousAt.comp_continuousWithinAt
    (f := fun v => (m, U, pos (w v), y v))
    (continuousWithinAt_const.prodMk (continuousWithinAt_const.prodMk
      ((pos.continuous.continuousAt.comp_continuousWithinAt (hw r hr)).prodMk (hy r hr)))))

lemma continuousOn_R (hp : T.PassOrd x z t) :
    ContinuousOn (fun r => I.R m U (pos (T.flowPhys r x).1.1.1) (T.flowPhys r x).1.2)
      (uIcc 0 t) := by
  have hc := h.continuousOn_soft hp
  exact continuousOn_R_aux hc.fst hc.snd.fst (fun _ => h.clear_flowPhys hp)

lemma p_sub (hp : T.PassOrd x z t) :
    x.2.2 - z.2.2 =
      ∫ r in (0 : ℝ)..t, I.R m U (pos (T.flowPhys r x).1.1.1) (T.flowPhys r x).1.2 := by
  have e := hp.integrate h.valid (h.continuousOn_soft hp).snd.snd.snd
    (h.continuousOn_R hp).neg (fun u hu ho => by
      have d := dsnd (dsnd (hp.deriv_phys h.valid hu ho))
      rw [h.vec_snd ho] at d
      exact d) right_mem_uIcc
  simp only [hp.flowPhys_zero, hp.flowPhys_eq h.valid, Pi.neg_apply,
    intervalIntegral.integral_neg] at e
  rw [e, ← sub_eq_add_neg, sub_sub_cancel]

omit [Fintype α] in
lemma put (i) (x) (v) :
    T.put i x v = ((S.put i x.1.1 v, x.1.2), x.2) := by
  simp only [RegSys.put, RegSys.rest, h.inj_apply, h.proj,
    ContinuousLinearMap.comp_apply]
  exact Prod.ext (Prod.ext rfl (by simp)) (by simp)

lemma translate (hp : T.PassOrd x z t) (a : ℝ) :
    T.PassOrd (x.1, x.2.1, x.2.2 + a) (z.1, z.2.1, z.2.2 + a) t := by
  let f (w : TidePt κ d) := (w.1, w.2.1, w.2.2 + a)
  have hf : T.ModeMap T id 1 1 f := PassOrd.modeMap_id h.valid h.valid rfl
    (fun i w v => by rw [h.put, h.put])
  have e (w) : T.H (f w) = T.H w := by rw [h.H, h.H]
  refine (hp.map_phys (f := fun _ => f) (fun _ _ => hf)
    (by unfold f; fun_prop) ?_ ?_ ?_).1
  · intro u hu
    exact PassOrd.clear_id (h.dom.mpr ((h.dom (x := γ u)).mp (hp.flowPhys_mem h.valid hu)))
  · intro u hu ho
    rw [e, e]
    exact (hp.flowPhys_of_mem h.valid hu ho).energy h.valid
  · intro u hu ho
    have hv : T.vec (f (γ u)) = T.vec (γ u) := by
      have ho' : f (γ u) ∈ T.ordinary := h.ordinary.mpr ((h.ordinary (x := γ u)).mp ho)
      apply Prod.ext
      · simp only [h.vec_fst_slices ho', h.vec_fst_slices ho, h.H, f]
      · rw [h.vec_snd ho', h.vec_snd ho]
    rw [hv]
    have d := hp.deriv_phys h.valid hu ho
    exact (dfst d).prodMk ((dfst (dsnd d)).prodMk ((dsnd (dsnd d)).add_const a))

/-! ### Decoupling -/

local notation "Xo" => Y.vf (I.site m) ε (d := d)

private lemma H_sep {w : TidePt κ d} (hw : w.2.1 = 0 ∨ U = 0) :
    T.H w = S.H w.1.1 + Y.H (I.site m) ε w.1.2 := by
  rw [h.H, Ho]
  rcases hw with h0 | rfl
  · rw [h0, zero_mul, add_zero]
  · rw [R_zero, mul_zero, add_zero]

section

variable (hp : T.PassOrd x z t) (hd : x.2.1 = 0 ∨ U = 0)
include hp hd

private lemma along {u} (hu : u ∈ J) : (γ u).2.1 = 0 ∨ U = 0 := by
  rw [h.delta_flowPhys hp hu]; exact hd

-- Site component first: continuous through contacts and satisfying the independent ODE.
private lemma outer_eq {r} (hr : r ∈ J) :
    ε * r ∈ (Xo).times x.1.2 ∧ (Xo).flow (ε * r) x.1.2 = (γ r).1.2 := by
  have hg := hp.follow (r := r) h.valid (X := Xo) (e := ε) (f := fun u => (γ u).1.2)
    (h.continuousOn_soft hp).snd.fst (fun u hu => (h.clear_flowPhys hp hu).1)
  rw [hp.flowPhys_zero] at hg
  refine hg (fun u hu ho => ?_) hr
  have d := dsnd (dfst (hp.deriv_phys h.valid hu ho))
  rw [h.vec_fst ho (h.along hp hd hu)] at d
  exact d

-- Now project to the triple: energy check uses conservation along the site component.
private lemma inner_map :
    S.PassOrd x.1.1 z.1.1 t ∧ ∀ u ∈ J, S.flowPhys u x.1.1 = (γ u).1.1 := by
  have hf : T.ModeMap S id 1 1 (fun w => w.1.1) :=
    PassOrd.modeMap_id h.valid h.base h.k.symm (fun i w v => by rw [h.put])
  refine hp.map_phys (f := fun _ w => w.1.1) (fun _ _ => hf)
    continuous_snd.fst.fst.continuousOn
    (fun u hu => PassOrd.clear_id (h.dom.mp (hp.flowPhys_mem h.valid hu)).1) ?_ ?_
  · intro u hu ho
    have e := (hp.flowPhys_of_mem h.valid hu ho).energy h.valid
    rw [h.H_sep (h.along hp hd hu), h.H_sep hd, ← (h.outer_eq hp hd hu).2, Y.H_flow] at e
    exact add_right_cancel e
  · intro u hu ho
    have d := dfst (dfst (hp.deriv_phys h.valid hu ho))
    rw [h.vec_fst ho (h.along hp hd hu)] at d
    exact d

lemma inner : S.PassOrd x.1.1 z.1.1 t := (h.inner_map hp hd).1

lemma outer :
    ε * t ∈ (Y.vf (I.site m) ε).times x.1.2 ∧
    (Y.vf (I.site m) ε).flow (ε * t) x.1.2 = z.1.2 := by
  rw [← hp.flowPhys_eq h.valid]
  exact h.outer_eq hp hd right_mem_uIcc

lemma flowPhys_fst {r : ℝ} (hr : r ∈ uIcc 0 t) :
    (T.flowPhys r x).1 =
      (S.flowPhys r x.1.1, (Y.vf (I.site m) ε).flow (ε * r) x.1.2) := by
  rw [(h.inner_map hp hd).2 r hr, (h.outer_eq hp hd hr).2]

end

/-- Decoupled passages, including existence by attachment. -/
lemma passOrd_iff (hd : x.2.1 = 0 ∨ U = 0) :
    let X := Y.vf (I.site m) ε (d := d)
    let y (r : ℝ) := X.flow (ε * r) x.1.2
    let q (r : ℝ) := pos (S.flowPhys r x.1.1).1
    T.PassOrd x z t ↔
      S.PassOrd x.1.1 z.1.1 t ∧
      ε * t ∈ X.times x.1.2 ∧ y t = z.1.2 ∧
      (∀ r ∈ uIcc 0 t, I.Clear U (q r) (y r)) ∧
      z.2.1 = x.2.1 ∧
      x.2.2 - z.2.2 = ∫ r in (0 : ℝ)..t, I.R m U (q r) (y r) := by
  intro X y q
  constructor
  · intro hp
    obtain ⟨ht, he⟩ := h.outer hp hd
    refine ⟨h.inner hp hd, ht, he, ?_, h.delta_eq hp, ?_⟩
    · intro r hr
      have hc := h.clear_flowPhys hp hr
      rw [h.flowPhys_fst hp hd hr] at hc
      exact hc
    · rw [h.p_sub hp]
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [h.flowPhys_fst hp hd hr]
  -- Attach the prescribed site trajectory to the inner passage; clearance is given,
  -- and the remaining momentum follows by a single quadrature.
  rintro ⟨hs, ht, he, hc, hd', hw⟩
  let g r := I.R m U (q r) (y r)
  let w r := x.2.2 - ∫ u in (0 : ℝ)..r, g u
  let f (r : ℝ) (v : Triple.Pt d) := ((v, y r), x.2.1, w r)
  have hd₁ r (hr : r ∈ J) : HasDerivWithinAt y (ε • X.vec (y r)) J r := by
    have dd : HasDerivAt (ε * ·) ε r := by simpa using (hasDerivAt_id' r).const_mul ε
    exact ((X.hasDerivAt_flow (X.uIcc_subset_times ht (PassOrd.interval_mul ε hr))).scomp
      r dd).hasDerivWithinAt
  have hy : ContinuousOn y J := fun _ hr => (hd₁ _ hr).continuousWithinAt
  have hg : ContinuousOn g J := continuousOn_R_aux
    (hs.continuousOn_flowPhys h.base (g := Prod.fst)
      (fun i w v => by rw [Prod.fst_add, h.horizontal, add_zero]) continuous_fst.continuousOn)
    hy hc
  have hd₂ r (hr : r ∈ J) : HasDerivWithinAt w (-g r) J r :=
    (PassOrd.primitive_deriv hg hr).const_sub _
  have cw : ContinuousOn w J := fun _ hr => (hd₂ _ hr).continuousWithinAt
  have hf r : S.ModeMap T id 1 1 (f r) := PassOrd.modeMap_id h.base h.valid h.k
    (fun i z v => by rw [h.put])
  have h₀ : f 0 x.1.1 = x := by simp [f, y, w]
  have ht' : f t z.1.1 = z := by
    have : w t = z.2.2 := by unfold w g; rw [← hw, sub_sub_cancel]
    simp only [f, he, this, ← hd']
  rw [← ht', ← h₀]
  refine (hs.map_phys (fun r _ => hf r) ?_ ?_ ?_ ?_).1
  · exact (continuous_snd.continuousOn.prodMk
      (hy.comp continuous_fst.continuousOn (fun _ => id))).prodMk
      (continuousOn_const.prodMk (cw.comp continuous_fst.continuousOn (fun _ => id)))
  · exact fun r hr => PassOrd.clear_id (h.dom.mpr ⟨hs.flowPhys_mem h.base hr, hc r hr⟩)
  · intro r hr ho
    have e := (hs.flowPhys_of_mem h.base hr ho).energy h.base
    rw [h₀, h.H_sep (w := f _ _) hd, h.H_sep hd]
    simp only [f, y, X, Y.H_flow, e]
  · intro r hr ho
    have ho' : f r (S.flowPhys r x.1.1) ∈ T.ordinary := h.ordinary.mpr ⟨ho, hc r hr⟩
    rw [← Prod.eta (T.vec _), h.vec_fst ho' hd, h.vec_snd ho']
    exact ((hs.deriv_phys h.base hr ho).prodMk (hd₁ r hr)).prodMk
      ((hasDerivWithinAt_const _ _ _).prodMk (hd₂ r hr))

lemma passOrd_zero (hU : U = 0) :
    T.PassOrd x z t ↔
      S.PassOrd x.1.1 z.1.1 t ∧
      ε * t ∈ (Y.vf (I.site m) ε).times x.1.2 ∧
      (Y.vf (I.site m) ε).flow (ε * t) x.1.2 = z.1.2 ∧
      z.2 = x.2 := by
  subst U
  refine Iff.trans (h.passOrd_iff (.inr rfl)) ?_
  simp only [clear_zero, R_zero, intervalIntegral.integral_zero, sub_eq_zero]
  constructor
  · rintro ⟨a, b, c, -, d, e⟩
    exact ⟨a, b, c, Prod.ext d e.symm⟩
  · rintro ⟨a, b, c, d⟩
    rw [d]
    exact ⟨a, b, c, fun _ hr => (Xo).flow_mem ((Xo).uIcc_subset_times b (PassOrd.interval_mul ε hr)),
      rfl, rfl⟩

end StickIdx.Tidal
end OAI.MathematicalPhysics.NewtonianGravity
