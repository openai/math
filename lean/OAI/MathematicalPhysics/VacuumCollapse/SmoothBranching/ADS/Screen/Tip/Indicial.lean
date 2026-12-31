module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Harmonics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.FlatCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Indicial flat Einstein solution

Proof of `FixTheory`. On stationary fields write the operator as Laplace
plus gauge. Use the Poisson solver. To finish we want a harmonic
tensor transporting a prescribed divergence (the gauge defect,
after incompatibility contribution); this is explicit using harmonic
primitives. In degree zero the obstruction is instead read by flux.

This solves for single Notes in our edition; width, family
variation and the gain of two derivatives are included. See `Tip.Fix`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Indicial

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Harmonics Filter
open Cal (D)
open Ext Ext.G.Tide

local notation "η" => keta 4

section
variable [Zoom] {x : X4} {h : SS.Ten} {p q : ℝ} {k : ℤ}

open Ext.EE.Spot

/-- Raised trace reversal. -/
def star : T4 →ₗ[K] T4 where
  toFun A := η * EE.rev η η A * η
  map_add' _ _ := by rw [EE.rev_add, mul_add, add_mul]
  map_smul' _ _ := by rw [EE.rev_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma star_symm {A : T4} (hA : A.IsSymm) : (star A).IsSymm := by
  unfold Matrix.IsSymm
  change (η * EE.rev _ _ _ * η)ᵀ = η * EE.rev _ _ _ * η
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_keta,
    EE.rev_isSymm (transpose_keta _) _ hA, mul_assoc]

lemma star_star (A : T4) : star (star A) = A := by
  have e := eta_metric.rev_raise (EE.rev η η A)
  rw [eta_inv, eta_rev_rev] at e
  change η * EE.rev η η (EE.raise η _) * η = _
  rw [e]
  simp only [EE.raise, ← mul_assoc, keta_mul_self, one_mul]
  rw [mul_assoc, keta_mul_self, mul_one]

lemma star_price {A : T4} (hA : Price q A) : Price q (star A) := by
  simpa using! (price_eta.matMul (price_rev hA)).matMul price_eta

lemma star_entry (A : T4) (i j : I4) :
    star A i j = sgn i * A i j * sgn j -
      (if i = j then sgn j * (EE.half * ∑ a, sgn a * A a a) else 0) := by
  change (η * EE.rev η η A * η) i j = _
  have e : EE.pair η A = ∑ a, sgn a * A a a := by
    simp [EE.pair, keta_four, Matrix.diagonal_apply]
  rw [EE.rev, e, mul_sub, Matrix.mul_smul, keta_mul_self, sub_mul, Matrix.smul_mul, one_mul]
  simp only [keta_four, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split
  · subst i; rw [mul_comm _ (sgn j)]
    ring
  · rw [mul_zero]

def row (i : I4) : T4 →ₗ[K] X4 where
  toFun A := A i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (M : I4 → X4) : T4 :=
  Matrix.of fun i j => sgn j * M i j + sgn i * M j i

def gauge (b : SS.Vec) (x : X4) : T4 :=
  star (lower (fun i => D i b x))

lemma price_lower {M : I4 → X4} (hp : Price q M) : Price q (lower M) := by
  intro i j
  simpa [lower] using ((price_sgn j).mul (hp i j)).add ((price_sgn i).mul (hp j i))

variable [ArcTheory] [Cal.ZoomTheory]

omit [Cal.ZoomTheory] in
lemma dm_eq (hh : HolAt h x) (i) : dm h x i = D i h x := by
  ext a b
  exact Dlin hh ((LinearMap.proj b).comp (row a)) i

set_option backward.isDefEq.respectTransparency.types false in
lemma div_eq (hh : HolAt h x) :
    divDen level h x = ∑ i, row i (D i h x) := by
  have E : christ level x = 0 := by
    unfold christ level
    rw [dm_const]
    ext
    simp [EE.christ]
  ext j
  simp [divDen, EE.divDen, E, dm_eq hh, row]

lemma hol_div (hh : HolAt h x) : HolAt (divDen level h) x := by
  apply (HolAt.sum (fun i _ => (holD hh i).linear (row i))).congr
  exact hh.eventually.mono fun _ hu => (div_eq hu).symm

lemma Ddiv (hh : HolAt h x) (j) :
    D j (divDen level h) x = ∑ i, row i (D j (D i h) x) := by
  rw [Deq (hh.eventually.mono fun _ hu => div_eq hu) j,
    Dsum (fun i => (holD hh i).linear (row i))]
  exact Finset.sum_congr rfl fun _ _ => Dlin (holD hh _) _ _

lemma breach_div (hh : HolAt h x) (hs : ∀ᶠ y in nhdsZ x, (h y).IsSymm) (j : I4) :
    sgn j * divDen level (fun y => star (h y)) x j = breach h j x := by
  rw [div_eq (hh.linear star), Finset.sum_apply]
  simp only [Dlin hh, ← dm_eq hh]
  change sgn j * (∑ i, star (dm h x i) i j) = _
  simp only [star_entry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_sub, sgn_cancel]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(dm_isSymm (Cal.niceM_zoom.mpr hh) hs i).apply j i, mul_comm _ (sgn j), sgn_cancel]
  ring

omit [Cal.ZoomTheory] [ArcTheory] in
lemma eta_det : (η).det = -1 := by
  rw [keta_four, Matrix.det_diagonal, Fin.prod_univ_succ, sgn_zero]
  simp [sgn_succ]

omit [ArcTheory] in
lemma chop_flat (h : SS.Ten) (x : X4) :
    chop level h x = (2 : K) • star (hessianRic (ddm h x)) := by
  have e : vol level x = 1 := by rw [vol, level, eta_det, Cal.rt_neg, Cal.rt_one]
  unfold chop linDensity
  rw [e]
  unfold level
  rw [dm_const, ddm_const, eta_metric.linDensity_vac (by simp)
      (by rw [eta_inv, ricci_eta, zero_smul]),
    eta_inv, linRicci_flat, zero_smul, sub_zero, mul_one]
  rfl

omit [ArcTheory] in
lemma chop_const (hh : HolAt h x) (C : T4) :
    chop level (fun y => h y + C) x = chop level h x := by
  rw [chop_flat, chop_flat, ddm_add (Cal.niceM_zoom.mpr hh) (.const _), ddm_const, add_zero]

lemma chop_eq (hh : HolAt h x) (ht : ∀ᶠ y in nhdsZ x, StationaryAt h y)
    (hs : ∀ᶠ y in nhdsZ x, (h y).IsSymm) :
    chop level h x =
      gauge (divDen level (fun y => star (h y))) x - lap (fun y => star (h y)) x := by
  rw [chop_flat, lap_lin hh, gauge, ← map_sub, ← map_smul]
  congr 1
  let b := divDen level (fun y => star (h y))
  have e (i j : I4) : sgn j * D i b x j = D i (breach h j) x := by
    have l := hol_div (hh.linear star)
    refine (Dlin l (sgn j • LinearMap.proj j) i).symm.trans (Deq ?_ i)
    filter_upwards [hh.eventually, eventually_eventually_nhdsZ hs] using fun y hy ey => breach_div hy ey j
  ext i j
  have d := breach_identity (Cal.niceM_zoom.mpr hh) ht hs i j
  have l : lapS (fun y => h y i j) x = lap h x i j :=
    (lap_apply _ x).symm.trans (lap_lin hh ((LinearMap.proj j).comp (row i)))
  rw [l, aFlat_eq, hessianA_eq, eta_rev_rev] at d
  change 2 * _ = sgn j * D i b x j + sgn i * D j b x i - _
  rw [e, e]
  linear_combination d

omit [ArcTheory] in
lemma level_metric : IsMetricAt level x :=
  ⟨.const _, Eventually.of_forall (fun _ => transpose_keta _), by simp [level, eta_det]⟩

omit [ArcTheory] in
lemma div_chop [EE.Theory] (hh : IsSymmAt h x) :
    divDen level (chop level h) x = 0 := by
  have e : density 0 (vol level) level x = 0 := by
    unfold density level
    simp [EE.scalar, EE.pair, eta_inv, dm_const, ddm_const, EE.density, EE.einstein,
      ricci_eta, EE.raise]
  rw [chop, level_metric.divDen_linDensity _ level_metric.isVolumeAt hh]
  ext
  simp [varDivDen, EE.divDen, e]

end

open Ext.EE.Spot

section
variable [Zoom] {x : X4} {h : SS.Ten} {b : SS.Vec} {p q : ℝ} {k : ℤ}

def even (b : SS.Vec) : Prop :=
  ∀ x ∈ punctured, ∀ j, b (parity x) j = signP j * b x j

lemma star_even (e : EvenAt h x) : EvenAt (fun y => star (h y)) x := by
  rw [even_iff] at *
  intro i j
  simp only [star_entry, e, signP_mul_self, one_mul]
  split
  · subst i
    rw [signP_mul_self, one_mul, one_mul]
  · ring

-- Common calculus context for the construction.

set_option linter.unusedSectionVars false
variable [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [EarTheory]

lemma par (hx : x ∈ punctured) : parity x ∈ punctured := by
  simpa [punctured, srad_parity]

lemma domain : ParDomain punctured := ⟨fun _ => punct_open, fun _ => par⟩

lemma symm (hh : Chord p k h) (hx : x ∈ punctured) : IsSymmAt h x :=
  ⟨Cal.niceM_zoom.mpr (hh.holAt _ hx), mem_of_superset (punct_open hx) (fun _ => hh.symm _)⟩

lemma char (hh : Chord p k h) (i j) :
    Character punctured (signP i * signP j) (fun y => h y i j) :=
  ⟨fun _ hx => (symm hh hx).nice i j,
    fun _ hx => even_iff.mp (hh.even _ hx) _ _⟩

lemma star_chord (hh : Chord p k h) : Chord p k (fun y => star (h y)) :=
  ⟨hh.linear star, fun _ hx => star_symm (hh.symm _ hx), fun _ hx => star_even (hh.even _ hx)⟩

lemma note_div (hh : Note p k h) (hp : 0 ≤ p) :
    Note p (k-1) (divDen level h) :=
  (Note.sum (fun i _ => (hh.D hp i).linear (row i))).congr hp
    fun _ hx => (div_eq (hh.holAt _ hx)).symm

lemma even_div (hh : Chord p k h) : even (divDen level h) := by
  intro x hx j
  rw [div_eq (hh.holAt _ hx), div_eq (hh.holAt _ (par hx)), Finset.sum_apply, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dm_eq (hh.holAt _ hx), ← dm_eq (hh.holAt _ (par hx))]
  have d := (char hh i j).diff domain i
  rw [signP_cancel] at d
  exact d.acts x hx

lemma note_gauge (hb : Note p k b) (hp : 0 ≤ p) :
    Note p (k-1) (gauge b) := by
  apply Note.linear _ star
  exact Note.matrix fun i j => (((hb.D hp i).apply j).const_smul (sgn j)).add
    (((hb.D hp j).apply i).const_smul (sgn i))

lemma even_gauge (hb : Note p k b) (he : even b) (hx : x ∈ punctured) :
    EvenAt (gauge b) x := by
  have e (i j) : D i b (parity x) j = signP i * signP j * D i b x j := by
    have c : Character punctured (signP j) (fun y => b y j) :=
      ⟨fun _ hy => (hb.holAt _ hy).apply _, fun y hy => he y hy j⟩
    simpa only [Cal.D_zoom, (hb.holAt _ hx).difZ_apply,
      (hb.holAt _ (par hx)).difZ_apply] using (c.diff domain i).acts x hx
  apply star_even
  rw [even_iff]; intro i j
  simp only [lower, Matrix.of_apply, e]
  ring

lemma even_lap (hh : Chord p k h) (hx : x ∈ punctured) : EvenAt (lap h) x := by
  rw [even_iff]; intro i j
  have e {y} (hy : y ∈ punctured) : lapS (fun z => h z i j) y = lap h y i j :=
    (lap_apply _ y).symm.trans (lap_lin (hh.holAt y hy) ((LinearMap.proj j).comp (row i)))
  rw [← e hx, ← e (par hx)]
  exact ((char hh i j).lap domain).acts x hx

lemma formula (hh : Chord p k h) (hx : x ∈ punctured) :
    chop level h x =
      gauge (divDen level (fun y => star (h y))) x - lap (fun y => star (h y)) x :=
  chop_eq (hh.holAt _ hx) (mem_of_superset (punct_open hx) (fun _ => hh.sta _))
    (symm hh hx).eventually_isSymm

lemma chopped (hh : Chord p k h) (hp : 0 ≤ p) : Chord p (k-2) (chop level h) := by
  have c := star_chord hh
  have d := note_div c.toNote hp
  refine ⟨?_, fun _ hx => level_metric.isSymmAt.linDensity_isSymm _ _ (symm hh hx), ?_⟩
  · have g := note_gauge d hp
    rw [show k-1-1=k-2 by omega] at g
    exact (g.sub (c.lap hp)).congr hp fun _ hx => (formula hh hx).symm
  intro x hx
  unfold EvenAt
  rw [formula hh hx, formula hh (par hx), mul_sub, sub_mul]
  exact congrArg₂ _ (even_gauge d (even_div c) hx) (even_lap c hx)

lemma price_chop (hh : Chord p k h)
    (hd : ∀ i j, InTune (k-2) q (D i (D j h))) :
    InTune (k-2) q (chop level h) := by
  apply inTune_iff.mpr
  intro x hx s hs
  have hx' := hh.holAt x hx
  have dd (i j) : Price (q - ((k-2 : ℤ) : ℝ) * s) (D i (D j (fun y => star (h y))) x) := by
    rw [Deq (hx'.eventually.mono fun _ hy => Dlin hy star j), Dlin (holD hx' j)]
    exact star_price (inTune_iff.mp (hd i j) x hx s hs)
  rw [formula hh hx, lap_apply]
  refine (star_price (price_lower ?_)).sub (Price.sum fun i _ => dd _ _)
  intro i
  change Price _ (D i _ _)
  rw [Ddiv (hx'.linear star)]
  exact Price.sum fun j _ => dd i j j

/-! ### Rotations and Poisson -/

lemma rot_action (z : K) : ∃ Q : KMat 3 3, Qᵀ * Q = 1 ∧ rot z = action Q := by
  have h (i : Fin 3) : rotM z 0 i.succ = 0 := by fin_cases i <;> rfl
  have h' (i : Fin 3) : rotM z i.succ 0 = 0 := by fin_cases i <;> rfl
  refine ⟨(rotM z).submatrix Fin.succ Fin.succ, ?_, ?_⟩
  · have e : (rotM z)ᵀ * rotM z = 1 := by
      rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
    ext i j
    have c := Matrix.ext_iff.mpr e i.succ j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, h, mul_zero, zero_add, Matrix.one_apply] at c
    simp only [Fin.succ_inj] at c
    rw [Matrix.one_apply]
    exact c
  · ext y i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [← rotM_mulVec]
      change _ ⬝ᵥ y = _
      rw [dotProduct, Fin.sum_univ_succ, h', zero_mul, zero_add]
      rfl

lemma rot_mem (z : K) : rot z x ∈ punctured ↔ x ∈ punctured := by
  simp [punctured, srad_rot]

lemma parity_rotM (z : K) : parityM * rotM z = rotM z * parityM := by
  apply Matrix.ext_of_mulVec_single
  simp only [← Matrix.mulVec_mulVec, rotM_mulVec, parityM_mulVec, parity_rot]
  exact fun _ => trivial

lemma eta_rotM (z : K) : η * rotM z = rotM z * η := by
  have e : η = -parityM := by
    ext i j
    simp [parityM_diag, keta_four, Matrix.diagonal_apply, signP]
    split <;> simp
  rw [e, neg_mul, mul_neg, parity_rotM]

lemma star_rot (z : K) (A : T4) :
    star ((rotM z)ᵀ * A * rotM z) = (rotM z)ᵀ * star A * rotM z := by
  rw [transpose_rotM]
  have u (w : K) : rotM (-w) * η * rotM w = η := by
    rw [← eta_rotM, mul_assoc, ← rotM_add, neg_add_cancel, rotM_zero, mul_one]
  have pair : EE.pair η (rotM (-z) * A * rotM z) = EE.pair η A := by
    rw [EE.pair_eq_trace, EE.pair_eq_trace, transpose_keta, ← mul_assoc,
      Matrix.trace_mul_cycle, ← mul_assoc, show rotM z * η * rotM (-z) = η by simpa using u (-z)]
  have rev : EE.rev η η (rotM (-z) * A * rotM z) = rotM (-z) * EE.rev η η A * rotM z := by
    rw [EE.rev, EE.rev, pair, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, u]
  change η * EE.rev η η _ * η = _ * (η * EE.rev η η A * η) * _
  rw [rev, ← mul_assoc, ← mul_assoc, eta_rotM]
  simp only [mul_assoc]
  rw [eta_rotM]

def conjugate (P : T4) : T4 →ₗ[K] T4 where
  toFun A := Pᵀ * A * P
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma turn_chord (hh : Chord p k h) (hp : 0 ≤ p) (z : K) :
    Chord p k (SS.turnTen z h) := by
  constructor
  · obtain ⟨Q, o, e⟩ := rot_action z
    unfold SS.turnTen
    rw [e]
    exact (hh.comp_action hp o).linear (conjugate _)
  · intro x hx
    unfold Matrix.IsSymm SS.turnTen
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hh.symm _ ((rot_mem z).mpr hx), mul_assoc]
  · intro x hx
    unfold EvenAt SS.turnTen
    rw [← parity_rot, hh.even _ ((rot_mem z).mpr hx), transpose_rotM,
      ← mul_assoc, ← mul_assoc, ← parity_rotM]
    simp only [mul_assoc]
    rw [parity_rotM]

variable [PoissonTheory]

lemma poisson_turn (hh : Note p (k-2) h) (hp : 0 ≤ p) (z : K) :
    poisson k (SS.turnTen z h) = SS.turnTen z (poisson k h) := by
  obtain ⟨Q, o, e⟩ := rot_action z
  unfold SS.turnTen
  rw [e]
  funext x
  refine ((hh.comp_action hp o).poisson_linear hp (conjugate _) _).trans ?_
  rw [hh.poisson_action hp o]
  rfl

lemma poisson_par {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {f : X4 → E} (hf : Note p (k-2) f) (hp : 0 ≤ p) (L : E →ₗ[K] E)
    (he : ∀ y ∈ punctured, f (parity y) = L (f y)) :
    poisson k f (parity x) = L (poisson k f x) := by
  have e : parity = action (-1) := by funext y; simp [parity, action, Matrix.neg_mulVec]
  rw [e, ← hf.poisson_action hp (by simp), ← hf.poisson_linear hp, ← e]
  rw [Tip.poisson_congr (k := k) (fun y hy => he y hy)]

lemma poisson_even (hb : Note p (k-2) b) (hp : 0 ≤ p) (he : even b) :
    even (poisson k b) := by
  let L : X4 →ₗ[K] X4 := LinearMap.pi (fun j => signP j • LinearMap.proj j)
  intro x _ j
  rw [poisson_par hb hp L (fun y hy => funext (he y hy))]
  rfl

lemma poisson_chord (hh : Chord p (k-2) h) (hp : 0 ≤ p) : Chord p k (poisson k h) := by
  refine ⟨(hh.solves hp).note, ?_, ?_⟩
  · intro x _
    let L : T4 →ₗ[K] T4 := ⟨⟨Matrix.transpose, Matrix.transpose_add⟩,
      fun _ _ => Matrix.transpose_smul ..⟩
    change L _ = _
    rw [← hh.poisson_linear hp L]
    exact congrFun (Tip.poisson_congr (fun _ hy => hh.symm _ hy)) x
  · have e (A) : conjugate parityM A = parityM * A * parityM := by
      change parityMᵀ * _ * _ = _
      rw [transpose_parityM]
    intro x _
    unfold EvenAt
    rw [← e]
    exact poisson_par hh.toNote hp (conjugate _) (fun y hy => (hh.even _ hy).trans (e _).symm)

end

/-! ### Linear device calculus -/

section
variable [Zoom] [ArcTheory] [Neck.FamilyTheory]
    {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {X S : Type} [Reps X S] {U : Set X}

/-- Lifting arc derivatives by passing to a closed subdisk. -/
lemma lifts_arc_dif {f : X → K → E} (h : ∀ x ∈ U, Arc (f x))
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ delta)) :
    LiftsOn (fun x => difZ (f x) 0 1) U := by
  let c := mon 2
  let g x (t : K) := f x (t * c)
  have b {t} (ht : Price 0 t) : Price 2 (t*c) := by simpa using ht.mul (Price.mon 2)
  have tate : ∀ x ∈ U, Neck.Tate (g x) := by
    intro x hx p
    have a := h x hx
    obtain ⟨q,hq⟩ := a.exists_price zero_lt_one
    obtain ⟨n,hn⟩ := exists_nat_gt (p-q)
    refine ⟨n, fun j => c^j • coeffZ (f x) j, fun t ht => ?_⟩
    have H := a.price_sub_sum_range_of_bound zero_lt_one hq (by norm_num) (b ht) n
    simp only [smul_smul, ← mul_pow]
    exact H.mono (by linarith only [hn])
  have hd := Neck.lifts_deriv tate (hl.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.mul (.const c)))
    (fun _ hx => ⟨hx.1, (b hx.2).high (by norm_num)⟩))
  refine ((LiftsOn.const c⁻¹).smul (hd.comp (LiftsOn.id.pair (.const 0))
    (fun _ hx => ⟨hx, show Price 0 (0 : K) from Price.zero⟩))).congr ?_
  intro x hx
  change c⁻¹ • difZ (g x) 0 1 = _
  have e : g x = fun t => f x (0 + t • c • 1) := by funext t; simp [g]
  rw [e, difZ_line, ((h x hx).atZ High.zero).difZ_dir_smul,
    inv_smul_smul₀ (ExactPrice.mon 2).ne_zero]

lemma lifts_discD [AFTheory] [AxK.Theory] {V : Set X4} {p : ℝ} (pos : V ⊆ punctured)
    (disc : ∀ y ∈ V, discAF p y ⊆ V)
    {f : X → X4 → E} (h : ∀ x ∈ U, ∀ y ∈ V, Hol (f x) (discAF p y) ∧ HolAt (f x) y)
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ V)) (i : I4) :
    LiftsOn (fun v => D i (f v.1) v.2) (U ×ˢ V) := by
  let c (v : X × X4) := srad v.2 * mon p
  have cl : LiftsOn c (U ×ˢ V) :=
    (model_srad.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul (.const _)
  have ne : ∀ v ∈ U ×ˢ V, c v ≠ 0 :=
    fun _ hv => mul_ne_zero (ne_of_gt (pos hv.2)) (ExactPrice.mon p).ne_zero
  let e : X4 := Pi.single i 1
  let g (v : X × X4) (t : K) := f v.1 (v.2 + t • c v • e)
  have mem {v : X × X4} (hv : v.2 ∈ V) {t} (ht : t ∈ delta) :
      v.2 + t • c v • e ∈ discAF p v.2 := by
    rw [show c v = srad v.2 * mon p from rfl, mul_smul, smul_comm t]
    apply Reed.mem_press _ (ne_of_gt (pos hv))
    simpa using High.smul_price ht ((Price.mon p).smul (Reed.price_basis i))
  have hd := lifts_arc_dif (f := g) (U := U ×ˢ V)
    (fun _ hv => (h _ hv.1 _ hv.2).1.arc
      ((Arc.const _).add (Arc.id.smul (.const _))) (fun _ => mem hv.2))
    (hl.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.add
      (LiftsOn.id.snd.smul ((cl.comp LiftsOn.id.fst (fun _ hv => hv.1)).smul (.const e)))))
      (fun _ hv => ⟨hv.1.1, disc _ hv.1.2 (mem hv.1.2 hv.2)⟩))
  apply ((cl.inv ne).smul hd).congr
  intro v hv
  dsimp only [g]
  rw [difZ_line, (h _ hv.1 _ hv.2).2.difZ_dir_smul, inv_smul_smul₀ (ne v hv)]
  rfl

end

-- Shared contexts below to keep the implementation plumbing light.

set_option linter.unusedSectionVars false

section
variable [Zoom] {E R : Type} [AddCommGroup E] [Module K E]

def mix (a b : K) (f g h : X4 → E) : Prop :=
  Set.EqOn (a • f + b • g) h punctured

variable [Prices E] [Arcs E] [Cart E] [Reps E R]

/-- A linear operation respecting lifts on bounded families. -/
structure Device (p : ℝ) (k l : ℤ) (Y : SS.Ten → X4 → E) : Prop where
  note {f} : Chord p k f → Note p l (Y f)
  lin {f g h a b} : Chord p k f → Chord p k g → Chord p k h →
    mix a b f g h → mix a b (Y f) (Y g) (Y h)
  lifts : ∀page X, ∀ {U : Set X} {f : X → SS.Ten} {q},
    (∀ x ∈ U, Chord p k (f x)) → (∀ x ∈ U, InTune k q (f x)) →
    LiftsOn (Function.uncurry f) (U ×ˢ punctured) →
    LiftsOn (fun v => Y (f v.1) v.2) (U ×ˢ punctured)

namespace Device

variable [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [EarTheory]
    [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {p : ℝ} {k l : ℤ} {Y Z : SS.Ten → X4 → E}

lemma id : Device p k k (fun f => f) :=
  ⟨fun h => h.toNote, fun _ _ _ e => e, fun _ _ h => h⟩

lemma congr (hy : Device p k l Y) (hp : 0 ≤ p)
    (e : ∀ f, Chord p k f → Set.EqOn (Y f) (Z f) punctured) : Device p k l Z := by
  refine ⟨fun h => (hy.note h).congr hp (e _ h), ?_, fun c b h =>
    (hy.lifts c b h).congr (fun _ hv => e _ (c _ hv.1) hv.2)⟩
  intro f g h a b hf hg hh r x hx
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ← e f hf hx, ← e g hg hx, ← e h hh hx]
  exact hy.lin hf hg hh r hx

lemma zero : Device p k l (fun _ _ => (0:E)) :=
  ⟨fun _ => Note.zero, fun _ _ _ _ _ _ => by simp, fun _ _ _ => .const _⟩

lemma linear {F S : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
    [Reps F S] [AddCommGroup S] [Module ℝ S] [RepsCart F S]
    (hy : Device p k l Y) (L : E →ₗ[K] F) : Device p k l (fun f x => L (Y f x)) := by
  refine ⟨fun h => (hy.note h).linear L, ?_, fun c b h => (hy.lifts c b h).linear L⟩
  intro f g h a b hf hg hh e x hx
  dsimp only
  rw [← hy.lin hf hg hh e hx, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul]

lemma c (hy : Device p k l Y) (a : K) : Device p k l (fun f x => a • Y f x) :=
  hy.linear (a • LinearMap.id)

lemma smul {m : ℤ} {z : F4} (hy : Device p k l Y) (hz : Note p m z) :
    Device p k (m+l) (fun f x => z x • Y f x) := by
  refine ⟨fun h => hz.smul (hy.note h), ?_, fun d b h =>
    (hz.lifts.comp LiftsOn.id.snd (fun _ hv => hv.2)).smul (hy.lifts d b h)⟩
  intro f g h a b hf hg hh e x hx
  dsimp only
  rw [← hy.lin hf hg hh e hx]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (z x) a, smul_comm (z x) b]

lemma sub (hy : Device p k l Y) (hz : Device p k l Z) :
    Device p k l (fun f x => Y f x - Z f x) := by
  refine ⟨fun h => (hy.note h).sub (hz.note h), ?_, fun d b h =>
    (hy.lifts d b h).sub (hz.lifts d b h)⟩
  intro f g h a b hf hg hh e x hx
  dsimp only
  rw [← hy.lin hf hg hh e hx, ← hz.lin hf hg hh e hx]
  simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

lemma pi {ι : Type} [Fintype ι] {y : SS.Ten → X4 → ι → E}
    (hy : ∀ i, Device p k l (fun f x => y f x i)) : Device p k l y :=
  ⟨fun h => .pi (fun i => (hy i).note h),
    fun f g h e _ hx => funext (fun i => (hy i).lin f g h e hx),
    fun d b h => .pi (fun i => (hy i).lifts d b h)⟩

lemma matrix {y : SS.Ten → SS.Ten}
    (hy : ∀ i j, Device p k l (fun f x => y f x i j)) : Device p k l y :=
  ⟨fun h => .matrix (fun i j => (hy i j).note h),
    fun f g h e _ hx => Matrix.ext (fun i j => (hy i j).lin f g h e hx),
    fun d b h => .matrix (fun i j => (hy i j).lifts d b h)⟩

lemma poissonY [PoissonTheory] {d : ℝ}
    (hy : Device p k (l-2) Y) (hp : 0 ≤ p)
    (bound : ∀ {f q}, Chord p k f → InTune k q f → InTune (l-2) (q-d) (Y f)) :
    Device p k l (fun f => poisson l (Y f)) := by
  refine ⟨fun h => ((hy.note h).solves hp).note, ?_, fun g b h => Tip.lifts_poisson hp
    (fun x hx => hy.note (g x hx)) (fun x hx => bound (g x hx) (b x hx)) (hy.lifts g b h)⟩
  intro f g h a b hf hg hh e x _
  have n : Note p (l-2) (a • Y f) := (hy.note hf).const_smul _
  have m : Note p (l-2) (b • Y g) := (hy.note hg).const_smul _
  rw [← Tip.poisson_congr (hy.lin hf hg hh e), n.poisson_add m hp,
    (hy.note hf).poisson_smul hp, (hy.note hg).poisson_smul hp]

variable [Neck.FamilyTheory]

lemma diff (hy : Device p k l Y) (hp : 0 ≤ p) (i : I4) :
    Device p k (l-1) (fun f => D i (Y f)) := by
  refine ⟨fun h => (hy.note h).D hp i, ?_, fun d b h =>
    lifts_discD (fun _ hx => hx) (fun _ hx _ hz =>
      Reed.pos_of_rate (cost_discAF (Reed.rate (ne_of_gt hx)).choose_spec hp hz))
      (fun _ hx y hy' => ⟨(hy.note (d _ hx)).hol y hy', (hy.note (d _ hx)).holAt y hy'⟩)
      (hy.lifts d b h) i⟩
  intro f g h a b hf hg hh e x hx
  have u := (hy.note hf).holAt x hx
  have v := (hy.note hg).holAt x hx
  have E : Y h =ᶠ[nhdsZ x] fun y => a • Y f y + b • Y g y :=
    mem_of_superset (punct_open hx) (fun _ ht => (hy.lin hf hg hh e ht).symm)
  rw [Deq E, Cal.D_zoom, ((HolAt.const a).smul u).difZ_add ((HolAt.const b).smul v),
    u.difZ_const_smul, v.difZ_const_smul]
  rfl

lemma divergence {y : SS.Ten → SS.Ten} (hy : Device p k l y) (hp : 0 ≤ p) :
    Device p k (l-1) (fun f => divDen level (y f)) := by
  let L : (I4 → T4) →ₗ[K] X4 :=
    { toFun := fun m => ∑ i, row i (m i)
      map_add' := by simp [Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum] }
  exact ((pi (hy.diff hp)).linear L).congr hp fun _ hf _ hx =>
    (div_eq ((hy.note hf).holAt _ hx)).symm

end Device
end

/-! ### Harmonic antiderivative

Fix one spatial derivative D. On homogeneous harmonics of degree m≥0,
D has a right inverse obtained from the raising operator R. Indeed
`D R_m = d_m + R_{m−1} D` (`d_m=2m+1`).
To find g with `D R_m g=f`, more generally with `a g + D R_m g=f`,
we recursively solve for Dg then set
`g=(f−R_{m−1}(Dg))/(a+d_m)`.
`primitive` returns the raised result.
-/

section
variable [Zoom] [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory]
    [EarTheory] [Neck.FamilyTheory] [PoissonTheory]

section
variable {x : X4} {f g : F4} {c : K} {m : ℤ} {q : ℝ}

def sqR (x : X4) : K := srad x ^ 2
def gap (m : ℤ) : K := 2 * m + 1
def raise (m : ℤ) (i : Fin 3) (f : F4) (x : X4) : K :=
  gap m * (x i.succ * f x) - sqR x * D i.succ f x

lemma sq_note {p} (hp : 0 ≤ p) : Note p 2 sqR := by
  unfold sqR
  simpa only [zpow_natCast] using! Note.rad hp (2:ℕ)

lemma sq_hol (hx : x ∈ punctured) : HolAt sqR x := (sq_note le_rfl).holAt x hx

lemma DM (hf : HolAt f x) (hg : HolAt g x) (i) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x :=
  Dprod hf hg _

lemma dc (hf : HolAt f x) (c : K) (i) :
    D i (fun y => c * f y) x = c * D i f x :=
  Dc hf _ _

lemma lap_prod (hf : HolAt f x) (hg : HolAt g x) :
    lap (fun y => f y * g y) x =
      lap f x * g x + f x * lap g x + 2 * ∑ i : Fin 3, D i.succ f x * D i.succ g x := by
  simp only [lap_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Deq ((hf.eventually.and hg.eventually).mono fun _ h => DM h.1 h.2 i.succ)]
  have u := holD hf i.succ
  have v := holD hg i.succ
  rw [show D i.succ _ x = _ from (u.mul hg).difZ_add (hf.mul v) _]
  change D i.succ (fun y => D i.succ f y * g y) x + D i.succ (fun y => f y * D i.succ g y) x = _
  rw [DM u hg, DM hf v]
  ring

lemma rad_hol (hx : x ∈ punctured) : HolAt srad x := by
  simpa only [zpow_one] using (Note.rad le_rfl 1).holAt x hx

lemma sq_D (hx : x ∈ punctured) (i : Fin 3) : D i.succ sqR x = 2 * x i.succ := by
  unfold sqR
  simp only [sq]
  rw [DM (rad_hol hx) (rad_hol hx), D_srad hx]
  change ((srad x)⁻¹ * x i.succ) * _ + _ * ((srad x)⁻¹ * x i.succ) = _
  have : srad x ≠ 0 := ne_of_gt hx
  field_simp
  ring

lemma sq_lap (hx : x ∈ punctured) : lap sqR x = 6 := by
  have e (i : Fin 3) : D i.succ (D i.succ sqR) x = 2 := by
    rw [Deq ((eventually_mem_set.mpr (punct_open hx)).mono fun _ hy => sq_D hy i),
      dc (holcoord _), Dcoord, ite_eq_left rfl, mul_one]
  rw [lap_apply]
  simp only [e]
  norm_num

lemma lap_sq_mul (hf : HolAt f x) (hx : x ∈ punctured) :
    lap (fun y => sqR y * f y) x = 6 * f x + sqR x * lap f x + 4 * euler f x := by
  rw [lap_prod (sq_hol hx) hf, sq_lap hx]
  simp only [sq_D hx, mul_assoc, ← Finset.mul_sum, euler, smul_eq_mul]
  ring

lemma lap_coord_mul (hf : HolAt f x) (i : Fin 3) :
    lap (fun y => y i.succ * f y) x = x i.succ * lap f x + 2 * D i.succ f x := by
  have l : lap (fun y => y i.succ) x = 0 := by
    rw [lap_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show D j.succ (fun y => y i.succ) = _ from funext (fun _ => Dcoord _ _), Cal.D_zoom,
      difZ_const]
  rw [lap_prod (holcoord _) hf, l]
  simp [Dcoord]

lemma D_raise (hx : x ∈ punctured) (hf : HolAt f x) (i : Fin 3) :
    D i.succ (raise m i f) x = gap m * f x + raise (m-1) i (D i.succ f) x := by
  have u := (holcoord i.succ).mul hf
  have v := sq_hol hx
  unfold raise
  rw [Dsub ((HolAt.const _).mul u) (v.mul (holD hf _)), dc u, DM (holcoord _) hf,
    DM v (holD hf _), Dcoord, ite_eq_left rfl, sq_D hx]
  unfold gap
  push_cast
  ring

structure Pure (m : ℤ) (c : K) (q : ℝ) (f : F4) : Prop where
  note : Note 0 m f
  harm : Harmonic f
  char : Character punctured c f
  price : InTune m q f

lemma Pure.d (h : Pure m c q f) (i : Fin 3) :
    Pure (m-1) (-c) q (D i.succ f) := by
  refine ⟨h.note.D le_rfl _, h.harm.D h.note le_rfl _, ?_, ?_⟩
  · simpa [signP, sgn_succ] using h.char.diff domain i.succ
  · simpa using h.note.price_D le_rfl h.price i.succ

lemma lap_raise (h : Pure m c q f) (i : Fin 3) : Harmonic (raise m i f) := by
  intro x hx
  have d := h.d i
  have hf := h.note.holAt _ hx
  have u := (holcoord i.succ).mul hf
  show lap (raise m i f) x = 0
  unfold raise
  have e : lap (fun y => gap m * (y i.succ * f y)) x = _ := lap_c u (gap m)
  rw [lap_sub ((HolAt.const _).mul u) ((sq_hol hx).mul (holD hf _)), e, lap_coord_mul hf,
    lap_sq_mul (holD hf _) hx, h.harm hx, d.harm hx, d.harm.euler_eq d.note le_rfl x hx]
  simp only [Pi.zero_apply, smul_eq_mul, gap]
  push_cast
  ring

lemma tune_mul {n : ℤ} (hf : InTune n 0 f) (hg : InTune m q g) :
    InTune (n+m) q (fun x => f x * g x) := by simpa using hf.smul hg

lemma tune_scale {d : K} (hd : Price 0 d) (hf : InTune m q f) :
    InTune m q (fun x => d * f x) :=
  inTune_iff.mpr fun x hx s hs => by simpa using hd.mul (inTune_iff.mp hf x hx s hs)

lemma Pure.raised (h : Pure m c q f) (i : Fin 3) :
    Pure (m+1) (-c) q (raise m i f) := by
  have d := h.d i
  have n : Note 0 (m+1) (raise m i f) := by
    have a := ((Note.coord i).mul h.note).const_smul (gap m)
    have b := (sq_note le_rfl).mul d.note
    rw [add_comm] at a
    rw [show 2+(m-1) = m+1 by omega] at b
    exact a.sub b
  refine ⟨n, lap_raise h i, ⟨fun x hx => n.holAt x hx, ?_⟩, ?_⟩
  · intro x hx
    unfold raise sqR
    rw [h.char.acts _ hx, d.char.acts _ hx, srad_parity, parity_slot, signP, sgn_succ]
    ring
  have pc : InTune 1 0 (fun y => y i.succ) := inTune_iff.mpr fun _ _ _ hs => by
    simpa using! (price_srad_iff.mp hs.price i)
  have ps : InTune 2 0 sqR := inTune_iff.mpr fun _ _ _ hs => by simpa [sqR] using hs.price.pow 2
  have dp : Price 0 (gap m) := by
    unfold gap
    exact Price.add (by simpa using (Price.ofNat 2).mul (Price.intCast m)) .one
  have a := tune_scale dp (tune_mul pc h.price)
  have b := tune_mul ps d.price
  rw [add_comm] at a
  rw [show 2+(m-1) = m+1 by omega] at b
  exact a.sub b

lemma Pure.scale (h : Pure m c q f) {v : K} (hv : Price 0 v) :
    Pure m c q (fun x => v * f x) := by
  refine ⟨h.note.const_smul _, ?_, h.char.scale _, tune_scale hv h.price⟩
  intro x hx
  refine (lap_c (h.note.holAt x hx) _).trans ?_
  rw [h.harm hx, Pi.zero_apply, smul_zero]

lemma Pure.sub (h : Pure m c q f) (k : Pure m c q g) :
    Pure m c q (fun x => f x - g x) := by
  refine ⟨h.note.sub k.note, ?_, h.char.sub k.char, h.price.sub k.price⟩
  intro x hx
  rw [lap_sub (h.note.holAt _ hx) (k.note.holAt _ hx), h.harm hx, k.harm hx, sub_self]
  rfl

lemma raise_congr (i : Fin 3) (e : Set.EqOn f g punctured) :
    Set.EqOn (raise m i f) (raise m i g) punctured := by
  intro x hx
  rw [raise, raise, e hx, Deq (mem_of_superset (punct_open hx) (fun _ ht => e ht))]

lemma constant_D (h : Pure 0 c q f) (i : Fin 3) : Set.EqOn (D i.succ f) 0 punctured := by
  obtain ⟨v,hv⟩ := h.harm.degree_zero h.note le_rfl
  intro x hx
  have e : f =ᶠ[nhdsZ x] fun _ => v := mem_of_superset (punct_open hx) (fun _ => hv _)
  rw [Deq e, Cal.D_zoom, difZ_const]
  rfl

def core (i : Fin 3) : ℕ → K → F4 → F4
  | 0, a, f => fun x => (a + gap 0)⁻¹ * f x
  | n+1, a, f =>
    let b := a + gap (n+1 : ℕ)
    fun x => b⁻¹ * (f x - raise n i (core i n b (D i.succ f)) x)

lemma divisor {a : K} (ha : 0 ≤ a) (n : ℕ) :
    0 < a + gap n ∧ Price 0 (a + gap n)⁻¹ := by
  have hb : 1 ≤ a + gap n := by
    unfold gap
    push_cast
    exact le_add_of_nonneg_of_le ha (le_add_of_nonneg_left (by positivity))
  have pos : 0 < a + gap n := zero_lt_one.trans_le hb
  exact ⟨pos, Price.one.of_le (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ hb)⟩

lemma core_spec (i : Fin 3) {n : ℕ} (h : Pure n c q f) {a : K} (ha : 0 ≤ a) :
    Pure n c q (core i n a f) ∧ ∀ x ∈ punctured,
      a * core i n a f x + D i.succ (raise n i (core i n a f)) x = f x := by
  induction n generalizing f c a with
  | zero =>
    obtain ⟨pos,cost⟩ := divisor ha 0
    simp only [Nat.cast_zero] at *
    rw [core]
    refine ⟨h.scale cost, fun x hx => ?_⟩
    rw [D_raise hx ((h.scale cost).note.holAt _ hx), raise_congr i (constant_D (h.scale cost) i) hx]
    have z (m) : raise m i 0 x = 0 := by
      change raise m i (fun _ => 0) x = _
      rw [raise, Cal.D_zoom, difZ_const]
      simp
    rw [z, add_zero, ← add_mul]
    exact mul_inv_cancel_left₀ pos.ne' _
  | succ n ih =>
    obtain ⟨pos,cost⟩ := divisor ha (n+1)
    have cast : ((n+1:ℕ):ℤ) - 1 = n := by omega
    let b := a + gap (n+1:ℕ)
    let y := core i n b (D i.succ f)
    let u x := b⁻¹ * (f x - raise n i y x)
    have d := h.d i
    rw [cast] at d
    obtain ⟨p,e⟩ := ih d pos.le
    have v : Pure (n+1:ℕ) c q (raise n i y) := by simpa [y,b] using p.raised i
    have pu : Pure (n+1:ℕ) c q u := (h.sub v).scale cost
    have dy : Set.EqOn (D i.succ u) y punctured := by
      intro x hx
      rw [dc ((h.sub v).note.holAt _ hx), Dsub (h.note.holAt _ hx) (v.note.holAt _ hx),
        ← show b * y x + D i.succ (raise n i y) x = _ from e x hx,
        add_sub_cancel_right, inv_mul_cancel_left₀ (show b ≠ 0 from pos.ne')]
    rw [core]
    refine ⟨pu, fun x hx => ?_⟩
    change a * u x + D _ (raise _ i u) x = _
    rw [D_raise hx (pu.note.holAt _ hx), cast, raise_congr i dy hx,
      ← add_assoc, ← add_mul]
    change b * (b⁻¹ * _) + _ = _
    rw [mul_inv_cancel_left₀ (show b ≠ 0 from pos.ne'), sub_add_cancel]

def primitive (n : ℕ) (i : Fin 3) (f : F4) : F4 :=
  raise n i (core i n 0 f)

lemma primitive_spec {n : ℕ} (h : Pure n c q f) (i : Fin 3) :
    Pure (n+1) (-c) q (primitive n i f) ∧ Set.EqOn (D i.succ (primitive n i f)) f punctured := by
  obtain ⟨p,e⟩ := core_spec i h le_rfl
  exact ⟨p.raised i, fun x hx => by simpa [primitive] using e x hx⟩

variable {p : ℝ} {k : ℤ} {Y : SS.Ten → F4}

lemma Device.raised (hy : Device p k m Y) (hp : 0 ≤ p) (i : Fin 3) :
    Device p k (m+1) (fun f => raise m i (Y f)) := by
  have a := (hy.smul (Note.coord i)).c (gap m)
  have b := (hy.diff hp i.succ).smul (sq_note hp)
  rw [add_comm] at a
  rw [show 2+(m-1) = m+1 by omega] at b
  exact a.sub b

lemma Device.to_core (hp : 0 ≤ p) (i : Fin 3) {n : ℕ} (hy : Device p k n Y) (a : K) :
    Device p k n (fun f => core i n a (Y f)) := by
  induction n generalizing Y a with
  | zero =>
    simp only [core]
    exact hy.c _
  | succ n ih =>
    simp only [core]
    have d := hy.diff hp i.succ
    rw [show ((n+1:ℕ):ℤ) - 1 = n by omega] at d
    have r := (ih d (a + gap (n+1:ℕ))).raised hp i
    rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega] at r
    exact (hy.sub r).c _

lemma Device.prim {n : ℕ} (hy : Device p k n Y) (hp : 0 ≤ p) (i : Fin 3) :
    Device p k (n+1) (fun f => primitive n i (Y f)) :=
  (hy.to_core hp i _).raised hp i

end

variable {p q : ℝ} {k : ℤ}

/-- Choose the spatial differentiation for each component of a divergence. -/
def slot (j : I4) : Fin 3 := Fin.cases 0 (fun i => i) j

def stitch (v : X4) : T4 :=
  Matrix.of fun i j =>
    if i = (slot j).succ then v j else if j = (slot i).succ then v i else 0

lemma stitch_symm (v : X4) : (stitch v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma stitch_sp (v : X4) (i : Fin 3) (j : I4) :
    stitch v i.succ j = if i = slot j then v j else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

def patch (n : ℕ) (b : SS.Vec) (x : X4) : T4 :=
  stitch (fun j => primitive n (slot j) (fun y => b y j) x)

lemma Device.patchY {n : ℕ} {Y : SS.Ten → SS.Vec} (hy : Device p k n Y) (hp : 0 ≤ p) :
    Device p k (n+1) (fun f => patch n (Y f)) := by
  have r (j) : Device p k (n+1) (fun f => primitive n (slot j) (fun y => Y f y j)) :=
    (hy.linear (LinearMap.proj j)).prim hp _
  apply Device.matrix
  intro i j
  simp only [patch, stitch, Matrix.of_apply]
  split_ifs
  · exact r _
  · exact r _
  · exact Device.zero

lemma Pure.zero {c : K} : Pure k c q (fun _ => 0) := by
  refine ⟨Note.zero, ?_, ⟨fun _ _ => HolAt.const _, by simp⟩, InTune.zero⟩
  intro x _
  have e := lap_c (x := x) (HolAt.const (0 : K)) 0
  simpa using e

lemma patch_spec {n : ℕ} {b : SS.Vec} (hp : 0 ≤ p)
    (hb : Note p n b) (ha : Harmonic b) (he : even b) (ht : InTune n q b) :
    Chord p (n+1) (patch n b) ∧ Harmonic (patch n b) ∧ InTune (n+1) q (patch n b) ∧
    Set.EqOn (divDen level (patch n b)) b punctured := by
  have h (j) : Pure n (signP j) q (fun y => b y j) := by
    refine ⟨(ha.note_zero hb hp).apply _, ?_, ⟨fun _ hx => (hb.holAt _ hx).apply _,
      fun _ hx => he _ hx j⟩, ?_⟩
    · intro x hx
      refine (lap_lin (hb.holAt x hx) (LinearMap.proj j)).trans ?_
      rw [ha hx]; rfl
    · exact fun _ hx => ht _ hx j
  have e (i j) : Pure (n+1) (signP i * signP j) q (fun y => patch n b y i j) := by
    simp only [patch, stitch, Matrix.of_apply]
    have s (l : Fin 3) : signP l.succ = -1 := rfl
    split_ifs
    · subst i
      rw [s, neg_one_mul]
      exact (primitive_spec (h j) _).1
    · subst j
      rw [s, mul_neg_one]
      exact (primitive_spec (h i) _).1
    · exact Pure.zero
  have note : Note p (n+1) (patch n b) := .matrix fun i j => (e i j).note.mono hp
  refine ⟨⟨note, fun _ _ => stitch_symm _, fun _ hx =>
    even_iff.mpr fun i j => (e i j).char.acts _ hx⟩, ?_, fun x hx i j => (e i j).price x hx, ?_⟩
  · intro x hx
    ext i j
    exact (lap_lin (note.holAt _ hx) ((LinearMap.proj j).comp (row i))).symm.trans
      ((e i j).harm hx)
  intro x hx
  ext j
  rw [div_eq (note.holAt _ hx), Fin.sum_univ_succ, D0 (note.sta _ hx), map_zero, zero_add,
    Finset.sum_apply]
  let y := primitive n (slot j) (fun x => b x j)
  have g (i : Fin 3) : row i.succ (D i.succ (patch n b) x) j = if i = slot j then b x j else 0 := by
    rw [← dm_eq (note.holAt _ hx)]
    change D i.succ (fun x => patch n b x i.succ j) x = _
    rw [show (fun x => patch n b x i.succ j) = (fun x => if i = slot j then y x else 0) from
        funext (fun _ => stitch_sp _ _ _)]
    split_ifs
    · subst i; exact (primitive_spec (h j) _).2 hx
    · rw [Cal.D_zoom, difZ_const]
  simp [g]

/-! ### The solve

First solve Poisson for the (negative) raised trace reversal. Its
divergence solves Poisson for the incompatibility, thus differs
from a controlled term by a harmonic vector `beta`. In positive
degree we patch this divergence away. In degree zero we read it
from time flux below.
-/

def leak (k : ℤ) (f : SS.Ten) : SS.Vec :=
  poisson (k-1) (divDen level f)

def beta (k : ℤ) (f : SS.Ten) : SS.Vec :=
  divDen level (poisson k f) - leak k f

def repair (k : ℤ) (b : SS.Vec) : SS.Ten :=
  if k = 0 then 0 else patch (k-1).toNat b

def raw (k : ℤ) (f : SS.Ten) : SS.Ten :=
  repair k (beta k f) - poisson k f

def solution (k : ℤ) (f : SS.Ten) : SS.Ten :=
  punctured.indicator (fun x => star (raw k f x))

variable {f : SS.Ten}

lemma tune_div (hf : Note p k f)
    (hd : ∀ i, InTune (k-1) q (D i f)) :
    InTune (k-1) q (divDen level f) := by
  intro x hx
  rw [div_eq (hf.holAt _ hx), Finset.smul_sum]
  exact Price.sum fun i _ => hd i x hx i

lemma poisson_device (hp : 0 ≤ p) : Device p (k-2) k (poisson k) :=
  Device.id.poissonY (d := 0) hp (fun _ h => by rwa [sub_zero])

lemma beta_device (hp : 0 ≤ p) : Device p (k-2) (k-1) (beta k) := by
  have d : Device p (k-2) (k-1-2) (divDen level) := by
    rw [show k-1-2=k-2-1 by omega]
    exact Device.id.divergence hp
  apply ((poisson_device hp).divergence hp).sub
  apply d.poissonY (d := p) hp
  intro f q hf hq
  rw [show k-1-2=k-2-1 by omega]
  exact tune_div hf.toNote (hf.price_D hp hq)

lemma solution_device (hp : 0 ≤ p) (hk : 0 ≤ k) :
    Device p (k-2) k (solution k) := by
  have g : Device p (k-2) k (fun f => repair k (beta k f)) := by
    by_cases e : k = 0
    · simp only [repair, ite_eq_left e]
      exact Device.zero
    simp only [repair, ite_eq_right e]
    have d : Device p (k-2) (k-1).toNat (beta k) := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact beta_device hp
    simpa only [show ((k-1).toNat:ℤ)+1=k by omega] using d.patchY hp
  apply ((g.sub (poisson_device hp)).linear star).congr hp
  exact fun _ _ _ hx => by rw [solution, Set.indicator_of_mem hx]; rfl

lemma lap_div_poisson (hp : 0 ≤ p) (hf : Note p (k-2) f) :
    Set.EqOn (lap (divDen level (poisson k f))) (divDen level f) punctured := by
  intro x hx
  have sol := hf.solves hp
  let u := poisson k f
  have h := sol.note.holAt x hx
  have e (j) : D j (D j (divDen level (poisson k f))) x =
      ∑ i, row i (D j (D j (D i (poisson k f))) x) := by
    rw [Deq (h.eventually.mono fun _ hy => Ddiv hy j),
      Dsum (fun i => (holD (holD h i) j).linear (row i))]
    exact Finset.sum_congr rfl fun i _ => Dlin (holD (holD h i) j) _ _
  rw [lap_apply, div_eq (hf.holAt _ hx)]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have v : lap u =ᶠ[nhdsZ x] f := mem_of_superset (punct_open hx) (fun _ hy => sol.lap_eq hy)
  rw [← map_sum, ← lap_apply, ← Dlap h, Deq v]

variable [NoteElliptic] [KS2.Peter]

/-- Harmonic remainder inherits the cost by angular projection on the unit sphere.
Here v stands for the divergence and u the normalized particular solution. -/
lemma harmonic_cost {u v : SS.Vec} (hp : 0 ≤ p) (hv : Note p k v) (hu : Note p k u)
    (hvq : InTune k q v) (hn : KS2.project (ell k) (restrict u) = 0) (h : Harmonic (v-u)) :
    InTune k q (v-u) := by
  have pt : KS2.PeterOn X4 := KS2.Peter.forTarget _
  have d := h.degree (hv.sub hu) hp
  have vl := (restrict_reg hv).liftsOn
  have ul := (restrict_reg hu).liftsOn
  have e : restrict (v-u) = KS2.project (ell k) (restrict v) := by
    rw [← d.2, show restrict (v-u) = restrict v - restrict u from rfl,
      pt.project_sub vl ul, hn, sub_zero]
  have vr : Price q (restrict v) := by
    intro n
    have r : srad (ktx 0 n.1) = 1 := by
      simpa [Reed.emit] using Reed.emit_rad n zero_lt_one
    have P := hvq (ktx 0 n.1) (show 0 < _ by rw [r]; exact zero_lt_one)
    simpa [r, restrict] using P
  have w : Price q (restrict (v-u)) := by
    rw [e, ← sub_zero q]
    exact pt.price_project le_rfl (by simpa using Price.natCast (ell k)) vl vr
  intro x hx
  rw [h.homogeneous (hv.sub hu) hp _ hx, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (ne_of_gt hx))]
  exact w _

lemma leak_source (hp : 0 ≤ p) (hf : Chord p (k-2) f) :
    Note p (k-1-2) (divDen level f) := by
  rw [show k-1-2=k-2-1 by omega]
  exact note_div hf.toNote hp

lemma beta_spec (hp : 0 ≤ p) (hf : Chord p (k-2) f) (hfq : InTune (k-2) q f) :
    Note p (k-1) (beta k f) ∧ Harmonic (beta k f) ∧ even (beta k f) ∧ InTune (k-1) q (beta k f) := by
  have c := poisson_chord hf hp
  have d := note_div c.toNote hp
  have l := (leak_source hp hf).solves hp
  have h : Harmonic (beta k f) := by
    intro x hx
    refine (lap_sub (d.holAt x hx) (l.note.holAt x hx)).trans ?_
    rw [l.lap_eq hx, lap_div_poisson hp hf.toNote hx, sub_self]
    rfl
  refine ⟨d.sub l.note, h, ?_, harmonic_cost hp d l.note ?_ l.normalized h⟩
  · intro x hx j
    simp only [beta, Pi.sub_apply, leak, even_div c x hx,
      poisson_even (leak_source hp hf) hp (even_div hf) x hx, mul_sub]
  exact tune_div c.toNote (c.grad hp (hf.price_poisson hp hfq)
    (hfq.congr (hf.solves hp).lap_eq.symm))

def ghost (k : ℤ) (f : SS.Ten) : SS.Vec := if k = 0 then beta k f else 0

lemma repair_spec (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f) (hfq : InTune (k-2) q f) :
    let s := repair k (beta k f)
    Chord p k s ∧ Harmonic s ∧ InTune k q s ∧
      Set.EqOn (divDen level s) (beta k f - ghost k f) punctured := by
  by_cases e : k = 0
  · simp only [repair, ghost, ite_eq_left e, sub_self]
    refine ⟨Chord.zero, ?_, InTune.zero, ?_⟩
    · intro x _
      have z := lap_c (x := x) (HolAt.const (0:T4)) 0
      simpa using! z
    · intro x _
      show divDen level (fun _ => 0) x = 0
      rw [div_eq (HolAt.const _)]
      simp [Cal.D_zoom, difZ_const]
  simp only [repair, ghost, ite_eq_right e, sub_zero]
  obtain ⟨d,h,v,t⟩ := beta_spec hp hf hfq
  have eq : ((k-1).toNat : ℤ) = k-1 := Int.toNat_of_nonneg (by omega)
  rw [← eq] at d t
  simpa only [eq, sub_add_cancel] using patch_spec hp d h v t

lemma solution_eq (x : X4) (hx : x ∈ punctured) :
    star (solution k f x) = raw k f x := by
  rw [solution, Set.indicator_of_mem hx, star_star]

structure Works (p : ℝ) (k : ℤ) (f : SS.Ten) : Prop where
  chord : Chord p k (solution k f)
  lap_eq : Set.EqOn (lap (fun x => star (solution k f x))) (-f) punctured
  div_eq : Set.EqOn (divDen level (fun x => star (solution k f x))) (-leak k f - ghost k f) punctured

lemma works_price (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f) (hfq : InTune (k-2) q f) :
    Works p k f ∧ InTune k q (solution k f) ∧ InTune (k-2) q (lap (solution k f)) := by
  obtain ⟨d,h,t,v⟩ := repair_spec hp hk hf hfq
  have c := poisson_chord hf hp
  have n : Chord p k (solution k f) :=
    (star_chord (d.sub c)).congr hp (fun _ hx => by rw [solution, Set.indicator_of_mem hx]; rfl)
  have e : Set.EqOn (lap (fun x => star (solution k f x))) (-f) punctured := by
    intro x hx
    rw [lap_congr (mem_of_superset (punct_open hx) (fun _ => solution_eq _))]
    refine (lap_sub (d.holAt _ hx) (c.holAt _ hx)).trans ?_
    rw [h hx, (hf.solves hp).lap_eq hx, Pi.zero_apply, zero_sub]
    rfl
  refine ⟨⟨n,e,?_⟩, inTune_iff.mpr ?_, inTune_iff.mpr ?_⟩
  · intro x hx
    have hs := d.holAt x hx
    have hu := c.holAt x hx
    trans divDen level (repair k (beta k f)) x - divDen level (poisson k f) x
    · rw [div_eq ((n.holAt _ hx).linear star), div_eq hs, div_eq hu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Deq (mem_of_superset (punct_open hx) (fun _ => solution_eq _)), ← map_sub, ← Dsub hs hu]
      rfl
    · rw [v hx]
      simp only [beta, Pi.sub_apply, Pi.neg_apply]
      abel
  · intro x hx s hs
    rw [solution, Set.indicator_of_mem hx]
    exact star_price (inTune_iff.mp (t.sub (hf.price_poisson hp hfq)) x hx s hs)
  · intro x hx s hs
    rw [← star_star (lap _ x), ← lap_lin (n.holAt x hx), e hx]
    exact star_price (inTune_iff.mp hfq.neg x hx s hs)

lemma works (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f) : Works p k f :=
  (works_price hp hk hf hf.bounded.choose_spec).1

/-- Error dressed with the ghost gauge is exactly minus the leaked gauge. -/
lemma dressed (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f)
    (hd : InTune (k-3) q (divDen level f)) :
    InTune (k-2) q (chop level (solution k f) - f + gauge (ghost k f)) := by
  have l := leak_source hp hf
  have s := l.solves hp
  rw [show k-3=k-1-2 by omega] at hd
  have t (i) : InTune (k-2) q (D i (leak k f)) := by
    simpa only [show k-1-1=k-2 by omega] using! s.note.grad hp (l.price_poisson hp hd)
      (hd.congr s.lap_eq.symm) i
  apply inTune_iff.mpr
  intro x hx r hr
  have w := works hp hk hf
  rw [Pi.add_apply, Pi.sub_apply, formula w.chord hx, w.lap_eq hx, Pi.neg_apply,
    sub_neg_eq_add, add_sub_cancel_right]
  let b := divDen level (fun y => star (solution k f y))
  have d (i) : D i (ghost k f) x = -D i (leak k f) x - D i b x := by
    have e : ghost k f =ᶠ[nhdsZ x] fun y => -leak k f y - b y :=
      mem_of_superset (punct_open hx) fun y hy => by
        change _ = -leak k f y - divDen level _ y
        rw [w.div_eq hy, Pi.sub_apply, Pi.neg_apply, sub_sub_cancel]
    have h : HolAt (leak k f) x := s.note.holAt _ hx
    rw [Deq e, Dsub h.neg (hol_div ((w.chord.holAt x hx).linear star))]
    rw [Cal.D_zoom, h.difZ_neg]
    rfl
  have p : gauge b x + gauge (ghost k f) x = -gauge (leak k f) x := by
    unfold gauge
    rw [← map_add, ← map_neg]
    congr 1
    ext
    simp [lower, d]
    ring
  rw [p]
  exact (star_price (price_lower (fun i => inTune_iff.mp (t i) x hx r hr))).neg

/-! ### Time flux detects the ghost -/

section
omit [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory]
  [EarTheory] [Neck.FamilyTheory] [PoissonTheory] [KS2.Peter] [NoteElliptic]

lemma flux_add (g u v : SS.Ten) (X : SS.Vec) (r : K) :
    flux g (u+v) X r = flux g u X r + flux g v X r := by
  simp only [flux, Pi.add_apply, Matrix.add_mulVec, dotProduct_add, integralZ_add, mul_add]

variable [GenericAPI.BoundTheory] [KAreaRender]

lemma sphere_price {v : KS2 → K} (hv : Lifts v) (h : ∀ n, Price q (v n)) :
    Price q (integralZ kArea2 v) := by
  simpa using price_integralZ_finite (exactPrice_mass_kArea 2).price hv (fun n _ => h n)

end

variable [GenericAPI.BoundTheory] [KAreaRender]

lemma flux_price (hf : Note p (-2) f) (ht : InTune (-2) q f) {r : K} (hr : 0 < r) :
    Price q (flux level f (fun _ => dt) r) := by
  rw [flux, ← integralZ_const_mul]
  apply sphere_price
  · have y : Lifts (SS.ring r) := Reed.lifts_emit .id (.const _)
    have m : Set.MapsTo (SS.ring r) Set.univ punctured := fun n _ => Reed.emit_pos n hr
    exact (LiftsOn.const _).mul (LiftsOn.sum fun i _ => ((model_dr.lifts.comp y m).apply i).mul
      (((hf.lifts.comp y m).mulVec (.const (η *ᵥ dt))).apply i))
  · intro n
    let x := SS.ring r n
    have ex : srad x = r := Reed.emit_rad n hr
    have hx := ht x (Reed.emit_pos n hr)
    rw [neg_neg, show (2 : ℤ) = (2:ℕ) by rfl, zpow_natCast, ex] at hx
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_zero, zero_add, level]
      using! (price_dr x).kdot (hx.mulVec (price_eta.mulVec price_dt))

lemma flux_radial {b : SS.Vec} {v : X4}
    (hb : ∀ x ∈ punctured, b x = (srad x)⁻¹ • v) {r : K} (hr : 0 < r) :
    flux level (gauge b) (fun _ => dt) r = kArea2.mass * v 0 := by
  rw [flux, ← integralZ_const_mul, ← smul_eq_mul, ← integralZ_const]
  apply integralZ_congr
  intro n _
  let x := SS.ring r n
  have ex : srad x = r := Reed.emit_rad _ hr
  have hx : x ∈ punctured := Reed.emit_pos _ hr
  have d (i : I4) : D i b x = (-(dr x i) / r^2) • v := by
    let L : K →ₗ[K] X4 := LinearMap.toSpanSingleton _ _ v
    have hn : srad x ≠ 0 := ne_of_gt hx
    have e : b =ᶠ[nhdsZ x] fun y => L (srad y)⁻¹ :=
      mem_of_superset (punct_open hx) (fun y hy => hb y hy)
    rw [Deq e, Dlin ((rad_hol hx).inv hn), Cal.D_zoom, (rad_hol hx).difZ_inv hn,
      ← Cal.D_zoom, D_srad hx, ex]
    rfl
  have d0 : dr x 0 = 0 := rfl
  have m (i : I4) :
      (gauge b x *ᵥ (η *ᵥ dt)) i = -(gauge b x i 0) := by
    rw [Matrix.mulVec_mulVec, dt_eq, keta_four]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, sgn_zero]
  change r^2 * (dr x ⬝ᵥ (gauge b x *ᵥ (η *ᵥ dt))) = v 0
  trans (dr x ⬝ᵥ dr x) * v 0
  · rw [dotProduct, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i using Fin.cases with
    | zero => simp [d0]
    | succ i =>
      rw [m, gauge, star_entry, ite_eq_right (Fin.succ_ne_zero _)]
      simp only [lower, Matrix.of_apply, sgn_zero, sgn_succ, d, d0, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  rw [dr_dot_self hx, one_mul]

lemma gauge_price {b : SS.Vec} (hb : Note p (-1) b) (ha : Harmonic b) (he : even b)
    (hp : 0 ≤ p) {r : K} (hr : 0 < r)
    (hf : Price q (flux level (gauge b) (fun _ => dt) r)) :
    InTune (-2) q (gauge b) := by
  obtain ⟨v,hv⟩ := ha.degree_neg_one hb hp
  have cost : Price q v := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [flux_radial hv hr] at hf
      have e := exactPrice_mass_kArea 2
      simpa [inv_mul_cancel_left₀ e.ne_zero] using e.inv.price.mul hf
    | succ i =>
      let n : KS2 := KSph.toSph 0
      let x := SS.ring 1 n
      have hx : x ∈ punctured := Reed.emit_pos _ zero_lt_one
      have ex : srad x = 1 := Reed.emit_rad _ zero_lt_one
      have t := he x hx i.succ
      rw [hv x hx, hv _ (par hx), srad_parity, ex, inv_one, one_smul, signP, sgn_succ] at t
      rw [show v i.succ = 0 by linear_combination t/2]
      exact Price.zero
  have ct : InTune (-1) q b := by
    intro x hx
    rw [hv x hx, neg_neg, zpow_one, smul_inv_smul₀ (ne_of_gt hx)]
    exact cost
  apply inTune_iff.mpr
  intro x hx s hs
  have t := (ha.note_zero hb hp).price_D le_rfl ct
  rw [sub_zero] at t
  exact star_price (price_lower (fun i => inTune_iff.mp (t i) x hx s hs))

lemma error (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f)
    (hd : InTune (k-3) q (divDen level f))
    (hx : k = 0 → ∃ r : K, 0 < r ∧
      Price q (flux level (chop level (solution k f) - f) (fun _ => dt) r)) :
    InTune (k-2) q (chop level (solution k f) - f) := by
  have d := dressed hp hk hf hd
  suffices c : InTune (k-2) q (gauge (ghost k f)) by simpa using! d.sub c
  by_cases e : k = 0
  · subst k
    obtain ⟨r,hr,t⟩ := hx rfl
    rw [ghost, ite_eq_left rfl] at d ⊢
    obtain ⟨u,v,w,_⟩ := beta_spec hp hf hf.bounded.choose_spec
    have n := ((chopped (works hp hk hf).chord hp).sub hf).toNote
    have s := flux_price (f := _ + _) (n.add (note_gauge u hp)) d hr
    rw [flux_add] at s
    exact gauge_price u v w hp hr (by simpa using s.sub t)
  rw [ghost, ite_eq_right e]
  apply inTune_iff.mpr
  intro x _ s _
  apply star_price
  apply price_lower
  intro i
  change Price _ (D i (fun _ => (0:X4)) x)
  rw [Cal.D_zoom, difZ_const]
  exact Price.zero

/-! ### Package -/

lemma solution_zero_degree (f : SS.Ten) (x : X4) :
    solution 0 f x = -star (poisson 0 f x) := by
  by_cases e : x ∈ punctured
  · rw [solution, Set.indicator_of_mem e, raw, repair, ite_eq_left rfl, zero_sub, Pi.neg_apply,
      map_neg]
  · rw [solution, Set.indicator_of_notMem e, poisson, Set.indicator_of_notMem e, map_zero,
      neg_zero]

lemma solution_lin (hp : 0 ≤ p) (hk : 0 ≤ k) {g h : SS.Ten} {a b : K}
    (hf : Chord p (k-2) f) (hg : Chord p (k-2) g) (hh : Chord p (k-2) h)
    (e : mix a b f g h) :
    solution k h = a • solution k f + b • solution k g := by
  funext x
  by_cases hx : x ∈ punctured
  · exact ((solution_device hp hk).lin hf hg hh e hx).symm
  simp [solution, hx]

lemma solution_add (hp : 0 ≤ p) (hk : 0 ≤ k) {g : SS.Ten}
    (hf : Chord p (k-2) f) (hg : Chord p (k-2) g) :
    solution k (f + g) = solution k f + solution k g := by
  have e : mix 1 1 f g (f+g) := by rw [mix, one_smul, one_smul]; exact fun _ _ => rfl
  simpa using solution_lin hp hk hf hg (hf.add hg) e

lemma solution_smul (hp : 0 ≤ p) (hk : 0 ≤ k) (hf : Chord p (k-2) f) (c : K) :
    solution k (c • f) = c • solution k f := by
  have e : mix c 0 f f (c • f) := by rw [mix, zero_smul, add_zero]; exact fun _ _ => rfl
  simpa using solution_lin hp hk hf hf (hf.smul c) e

lemma solution_fixed (hp : 0 ≤ p) (hk : 0 ≤ k) : Fixed p k (solution k) where
  good h := (works hp hk h).chord
  price h t := (works_price hp hk h t).2.1
  grad h t := by
    obtain ⟨w,c,d⟩ := works_price hp hk h t
    exact w.chord.grad hp c d
  hess h t := by
    obtain ⟨w,c,d⟩ := works_price hp hk h t
    exact w.chord.hess hp c d
  error := error hp hk
  congr {f g} h e := by
    have m : mix 1 0 f f g := by rwa [mix, zero_smul, add_zero, one_smul]
    simpa using (solution_lin hp hk h h (h.congr hp e) m).symm
  add := solution_add hp hk
  smul := solution_smul hp hk
  turn h hk z := by
    subst k
    funext x
    rw [solution_zero_degree, poisson_turn h.toNote hp z,
      SS.turnTen, SS.turnTen, solution_zero_degree, star_rot, mul_neg, neg_mul]
  lifts := (solution_device hp hk).lifts
  arc h t := arc_weight
    (fun _ _ u v => ⟨u.add v, solution_add hp hk u v⟩)
    (fun _ u c => ⟨u.smul c, solution_smul hp hk u c⟩)
    (fun _ _ u c => (works_price hp hk u c).2.1) h t

end

theorem fixTheory [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory]
    [EE.Theory] [EarTheory] [Neck.FamilyTheory] [PoissonTheory] [NoteElliptic]
    [KS2.Peter] [GenericTheory] [KBridgeTheory] :
    FixTheory where
  fixed {_ p k} hp hk :=
    Classical.epsilon_spec (p := fun S => ∀ r, 0 ≤ r → Fixed r k S)
      ⟨_, fun _ hr => solution_fixed hr hk⟩ p hp
  div_note := note_div
  chopped := chopped
  div_chop h _ _ hx := div_chop (symm h hx)
  price_chop h _ := price_chop h
  chop_add_const C _ _ h := chop_const h C
  turn_chord := turn_chord

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Tip.Indicial.fixTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Indicial
