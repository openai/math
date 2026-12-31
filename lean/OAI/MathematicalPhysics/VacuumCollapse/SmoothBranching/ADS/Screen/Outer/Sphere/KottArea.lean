module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Kottler field: area-coordinates computation

For the first-order mass representative (ADS). We compute
the exact nonlinear Ricci at the equator using a diagonal
metric formula. Also change radial coordinate and linearize there.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Sphere

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Cal Matrix Ext Filter
open Ext.EE.Spot

variable [Zoom]

/-! ## Diagonal curvature -/

namespace Diag

variable {ι : Type} [DecidableEq ι] (r : ι) (u d : ι → K) (h : ι → ι → K)

-- d_i = g_{ii,r}, h_{ij} = g_{ii,jj}.

def delta (j : ι) := diagonal fun i => if j = r then d i else 0
def hess (j k : ι) := diagonal fun i => if j = k then h i j else 0

lemma gamma_same (a i : ι) :
    EE.christLow (delta r d) a i i =
      if a = r then EE.half * (if i = r then d i else -d i) else 0 := by
  simp only [EE.christLow, delta, diagonal_apply]
  by_cases e : i = a
  · subst a
    by_cases t : i = r <;> simp [t]
  · by_cases t : a = r
    · subst a; simp [e]
    · simp [e, t]

lemma gamma_diff {i j : ι} (e : i ≠ j) (a : ι) :
    EE.christLow (delta r d) a i j =
      (if a = j ∧ i = r then EE.half * d j else 0) +
      (if a = i ∧ j = r then EE.half * d i else 0) := by
  simp [EE.christLow, delta, diagonal_apply, e, mul_add, ite_and,
    @eq_comm _ a]

variable [Fintype ι]

lemma christ (a i j : ι) :
    EE.christ (diagonal u) (delta r d) a i j =
      u a * EE.christLow (delta r d) a i j := by
  simp [EE.christ_eq, diagonal_apply]

omit [Fintype ι] in
lemma symm (g : ι → K) : EE.IsSymmJet (diagonal g) (delta r d) (hess h) where
  isSymm := isSymm_diagonal _
  d_symm _ := isSymm_diagonal _
  dd_symm _ _ := isSymm_diagonal _
  comm j k := by by_cases e : j = k; subst j; rfl; simp [hess, e, Ne.symm e]

def R := EE.riemannLow (diagonal u) (delta r d) (hess h)

lemma curv : EE.IsCurv (R r u d h) :=
  (symm r d h 0).riemannLow_isCurv (isSymm_diagonal _)

lemma off {i j : ι} (e : i ≠ j) (a : ι) :
    R r u d h a i a j = 0 := by
  have c := curv r u d h
  by_cases xi : a = i
  · subst a; exact eq_zero_of_neg_eq (c.skew_left ..).symm
  by_cases xj : a = j
  · subst a; exact eq_zero_of_neg_eq (c.skew_right ..).symm
  have cut (b : ι) :
      EE.christLow (delta r d) b j a * EE.christ (diagonal u) (delta r d) b a i -
      EE.christLow (delta r d) b a a * EE.christ (diagonal u) (delta r d) b j i = 0 := by
    apply sub_eq_zero.mpr
    trans 0
    · rw [christ, gamma_diff r d (Ne.symm xj)]
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; simp [gamma_diff _ _ xi, e, xi]
      · split
        · next h => obtain ⟨rfl,rfl⟩ := h; simp [gamma_diff _ _ xi, e.symm, (Ne.symm xj)]
        · simp
    · rw [christ, gamma_same, gamma_diff _ _ e.symm]
      by_cases t : b = r
      · subst b
        have w : ¬(r = i ∧ j = r) := fun f => e (f.2.trans f.1).symm
        have w' : ¬(r = j ∧ i = r) := fun f => e (f.2.trans f.1)
        rw [ite_eq_right w, ite_eq_right w']; simp
      · rw [ite_eq_right t, zero_mul]
  simp [R, EE.riemannLow, cut, hess, e, e.symm, xj, (Ne.symm xi)]

lemma plane {i j : ι} (e : i ≠ j) :
    R r u d h i j i j =
      -(h i j + h j i) / 2 +
      (if i = r then u j * d j ^ 2 + u i * d i * d j
       else if j = r then u i * d i ^ 2 + u j * d i * d j
       else -(u r * d i * d j)) / 4 := by
  rw [R, EE.riemannLow, Finset.sum_sub_distrib]
  simp only [christ, gamma_same, gamma_diff _ _ e, gamma_diff _ _ e.symm,
    hess, diagonal_apply, ite_eq_right e, ite_eq_right e.symm, ite_true]
  have hv : (EE.half : K) = 1 / 2 := by simp [EE.half]
  by_cases ei : i = r
  · subst r; simp [e.symm, hv]; ring
  by_cases ej : j = r
  · subst r; simp [e, hv]; ring
  simp [ei, ej, hv]; ring

lemma ric (i j : ι) :
    EE.ricci (diagonal u) (delta r d) (hess h) i j =
      if i = j then ∑ a, u a * R r u d h a i a i else 0 := by
  simp [EE.ricci, EE.contract, (symm r d h 0).riemannUp_eq, diagonal_apply, ←R.eq_def]
  split
  · next e => subst j; rfl
  · next e => simp [off _ _ _ _ e]

end Diag

/-! ## Area metric -/

-- Coordinates (time, longitude, radius, latitude).

def diag4 (T B C : K) (w : K) : KMat 4 4 :=
  diagonal ![T, C * w^2, B, C]

def f (m s : K) : K := 1 + s^2 - 2 * m / s
def area (m : K) (y : KV 4) : KMat 4 4 :=
  diag4 (-(f m (y 2))) (f m (y 2))⁻¹ ((y 2)^2) (K.cos (y 3))

namespace Area

def f₁ (m s : K) : K := 2 * s + 2 * m / s^2
def f₂ (m s : K) : K := 2 - 4 * m / s^3

section
variable (s F F₁ F₂ b : K)

def g : KV 4 := ![-F, s^2, F⁻¹, s^2]
def u : KV 4 := ![-F⁻¹, 1/s^2, F, 1/s^2]
def d : KV 4 := ![-F₁, 2*s, -F₁/F^2, 2*s]
def h : Fin 4 → KV 4 := ![
  ![0,0,-F₂,0],
  ![0,0,2,-(2*s^2)],
  ![0,0,b,0],
  ![0,0,2,0]]

lemma unit (hs : s ≠ 0) (hf : F ≠ 0) :
    diagonal (g s F) * diagonal (u s F) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [g, u, hs, hf]

omit [Zoom] in
lemma cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

lemma contract (hs : s ≠ 0) (hf : F ≠ 0)
    (rad : F₂ / 2 + F₁ / s = 3) (ang : F + s * F₁ = 1 + 3 * s^2) :
    EE.ricci (diagonal (u s F)) (Diag.delta 2 (d s F F₁)) (Diag.hess (h s F₂ b)) =
      (-3 : K) • diagonal (g s F) := by
  ext i j
  rw [Diag.ric, Matrix.smul_apply, diagonal_apply]
  split
  swap; · exact (smul_zero _).symm
  subst j
  let Ksec := Diag.R 2 (u s F) (d s F F₁) (h s F₂ b)
  have c : EE.IsCurv Ksec := Diag.curv ..
  let S := fun a i => Ksec a i a i
  have same a : S a a = 0 := eq_zero_of_neg_eq (c.skew_left ..).symm
  have flip a i : S a i = S i a := by
    unfold S
    rw [c.skew_left, c.skew_right i, neg_neg]
  have k02 : S 0 2 = F₂ / 2 := by
    unfold S Ksec; rw [Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]
    field_simp; ring
  have k13 : S 1 3 = s^2 * (1 - F) := by
    unfold S Ksec; rw [Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]; ring
  have k01 : S 0 1 = s * F * F₁ / 2 := by
    unfold S Ksec; rw [Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]; ring
  have k21 : S 2 1 = -(s * F₁ / (2*F)) := by
    unfold S Ksec; rw [Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]
    field_simp; ring
  have k03 : S 0 3 = S 0 1 := by
    unfold S Ksec
    rw [Diag.plane _ _ _ _ (by decide), Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]
  have k23 : S 2 3 = S 2 1 := by
    unfold S Ksec
    rw [Diag.plane _ _ _ _ (by decide), Diag.plane _ _ _ _ (by decide)]
    simp [d, h, u]
  have rel : F₂ = 2 * (3 - F₁ / s) := by linear_combination 2 * rad
  have rel' : 1 - F = s * F₁ - 3 * s^2 := by linear_combination -ang
  change ∑ a, u s F a * S a i = _
  rw [Fin.sum_univ_four]
  rcases cases4 i with rfl|rfl|rfl|rfl
  · change _ + _ + _ + _ = -3 * -F
    rw [same, flip 1, flip 2, flip 3, k02, k03, k01, rel]
    simp [u]; field_simp; ring
  · rw [same, flip 3, k13, k21, k01, rel']
    simp [u, g]; field_simp; ring
  · rw [same, flip 1, flip 3, k23, k02, k21, rel]
    simp [u, g]; field_simp; ring
  · rw [same, k13, k23, k21, k03, k01, rel']
    simp [u, g]; field_simp; ring
end

/-- Scalar jet of a diagonal entry on the equatorial locus. -/
structure Jet (y : KV 4) (a : KV 4 → K) (b : K) (c : KV 4) : Prop where
  ok : nice a y
  d (i) : D i a y = if i = 2 then b else 0
  dd (i j) : D i (D j a) y = if i = j then c i else 0

variable [Cal.ZoomTheory] {y : KV 4}

lemma jetZero (y : KV 4) : Jet y (fun _ => 0) 0 0 where
  ok := nice_const _
  d _ := by simp [D_const]
  dd _ j := by
    rw [show D j (fun _ => 0 : KV 4 → K) = fun _ => 0 from funext fun _ => D_const ..]
    simp [D_const]

lemma second {a : K → K} (k) (ha : niceAt a (y k)) (i j) :
    D i (D j (fun x => a (x k))) y =
      if i = j then (if i = k then dot (dot a) (y k) else 0) else 0 := by
  have e : D j (fun x => a (x k)) =ᶠ[hood y]
      fun x => (if j = k then (1 : K) else 0) * dot a (x k) := by
    filter_upwards [(nice_proj (x := y) k).tendsto.eventually ha.eventually] with x hx
    change niceAt a (x k) at hx
    rw [D_comp_scalar hx (nice_proj k), D_proj, smul_eq_mul]
  rw [D_congr ((ha.comp_spatial (nice_proj k)).diff j) e,
      D_const_mul _ (ha.diff.comp_spatial (nice_proj k)),
      D_comp_scalar ha.diff (nice_proj k), D_proj, smul_eq_mul]
  by_cases h : i = j
  · subst i; split <;> simp
  by_cases l : i = k
  · subst k; simp [h, Ne.symm h]
  simp [l]

lemma radial {a : K → K} {b c} (ha : niceAt a (y 2)) (hd : dot a (y 2) = b)
    (hc : dot (dot a) (y 2) = c) :
    Jet y (fun x => a (x 2)) b ![0,0,c,0] where
  ok := ha.comp_spatial (nice_proj _)
  d i := by rw [D_comp_scalar ha (nice_proj _), D_proj, hd]; simp
  dd i j := by rw [second _ ha, hc]; fin_cases i <;> rfl

lemma Jet.times {a b c} (p : Jet y a b c)
    {w e} (q : Jet y w 0 e) (wx : w y = 1)
    (new : KV 4) (eq : ∀ i, c i + a y * e i = new i) :
    Jet y (fun x => a x * w x) b new where
  ok := p.ok.mul q.ok
  d i := by rw [D_mul p.ok q.ok, p.d, q.d, wx]; simp
  dd i j := by
    have s : D j (fun x => a x * w x) =ᶠ[hood y] fun x => D j a x * w x + a x * D j w x := by
      filter_upwards [p.ok.eventually, q.ok.eventually] with x hx kx
      exact D_mul hx kx _
    rw [D_congr ((p.ok.mul q.ok).diff j) s,
      D_add ((p.ok.diff j).mul q.ok) (p.ok.mul (q.ok.diff j)),
      D_mul (p.ok.diff j) q.ok, D_mul p.ok (q.ok.diff j), p.dd, q.dd, q.d, q.d, wx]
    by_cases l : i = j <;> simp [l, eq]

lemma square (y : KV 4) :
    Jet y (fun x => x 2 ^ 2) (2 * y 2) ![0,0,2,0] := by
  have e : dot (fun s : K => s^2) = fun s => 2 * s := by
    funext s; rw [dot_pow niceAt.id, dot_id]; simp
  exact radial (a := fun s => s^2) (niceAt.id.pow 2) (by rw [e]) (by
    rw [e, dot_mul (.const _) .id, dot_id, dot_const]; simp)

lemma niceF (m : K) {s} (hs : s ≠ 0) : niceAt (f m) s :=
  ((niceAt.const _).add (niceAt.id.pow _)).sub ((niceAt.const _).div .id hs)

lemma first (m : K) {s} (hs : s ≠ 0) : dot (f m) s = f₁ m s := by
  unfold f f₁
  rw [dot_sub (((niceAt.const _).add (niceAt.id.pow _))) ((niceAt.const _).div .id hs),
    dot_add (.const _) (niceAt.id.pow _), dot_pow niceAt.id, dot_div (.const _) .id hs]
  simp [dot_const, dot_id, neg_div]

lemma nextF (m : K) {s} (hs : s ≠ 0) : dot (f₁ m) s = f₂ m s := by
  unfold f₁ f₂
  rw [dot_add ((niceAt.const _).mul .id) ((niceAt.const _).div (niceAt.id.pow _) (pow_ne_zero _ hs)),
      dot_mul (.const _) .id, dot_div (.const _) (niceAt.id.pow _) (pow_ne_zero _ hs),
      dot_pow niceAt.id]
  simp [dot_const, dot_id]
  field_simp; ring

lemma lapse (m) (hs : y 2 ≠ 0) :
    Jet y (fun x => -f m (x 2)) (-f₁ m (y 2)) ![0,0,-f₂ m (y 2),0] := by
  have nf := niceF m hs
  refine radial nf.neg (by rw [dot_neg nf, first m hs]) ?_
  have e : dot (fun s => -f m s) =ᶠ[hoodAt (y 2)] fun s => -f₁ m s := by
    filter_upwards [niceAt.id.eventually_ne hs] with s hz
    rw [dot_neg (niceF m hz), first m hz]
  have n : niceAt (f₁ m) (y 2) := ((niceAt.const _).mul .id).add
    ((niceAt.const _).div (niceAt.id.pow _) (pow_ne_zero _ hs))
  rw [dot_congr nf.neg.diff e, dot_neg n, nextF m hs]

variable [ElemTheory]

lemma angular (hz : y 3 = 0) :
    Jet y (fun x => K.cos (x 3)) 0 ![0,0,0,-1] := by
  have c : dot K.cos = fun t => -K.sin t := by
    funext t; rw [dot_zoom, (hasDifZ_cos _ _).difZ, mul_one]
  have d : dot K.sin 0 = 1 := by rw [dot_zoom, (hasDifZ_sin _ _).difZ, K.cos_zero, mul_one]
  have n : niceAt K.cos (y 3) := niceAt_zoom.mpr ⟨_, hol_cos _⟩
  have s : niceAt K.sin 0 := niceAt_zoom.mpr ⟨_, hol_sin _⟩
  refine ⟨n.comp_spatial (nice_proj _), fun i => ?_, fun i j => ?_⟩
  · rw [D_comp_scalar n (nice_proj _), c, hz]; simp [K.sin_zero]
  · rw [second _ n, c, hz, dot_neg s, d]; fin_cases i <;> rfl

lemma exact_value {m} (hs : y 2 ≠ 0) (hf : f m (y 2) ≠ 0) (hz : y 3 = 0) :
    IsMetricAt (area m) y ∧ ricci (area m) y = (-3 : K) • area m y := by
  let s := y 2
  let F := f m s
  let h' := h s (f₂ m s) (dot (dot (fun t => (f m t)⁻¹)) s)
  let d' := d s F (f₁ m s)
  have reg (i j) :
      Jet y (fun x => area m x i j) (if i = j then d' i else 0) (if i = j then h' i else 0) := by
    unfold area diag4
    by_cases e : i = j
    swap; · simp only [diagonal_apply, ite_eq_right e]; exact jetZero y
    subst j
    simp only [diagonal_apply_eq, ite_true]
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact lapse m hs
    · have j := angular hz
      have k : K.cos (y 3) = 1 := by rw [hz, K.cos_zero]
      have sq : Jet y (fun x => K.cos (x 3) ^ 2) 0 ![0,0,0,-2] := by
        simp only [sq]
        exact j.times j k _ (by intro i; rw [k]; fin_cases i <;> norm_num)
      exact (square y).times sq (by simp [k]) _ (by
        change ∀ i, _ = ![0,0,2,-(2*s^2)] i
        intro i; fin_cases i <;> simp [s]; ring)
    · exact radial ((niceF m hs).inv hf)
        (by rw [dot_inv (niceF m hs) hf, first m hs]; rfl) rfl
    · exact square y
  have value : area m y = diagonal (g s F) := by
    rw [area, diag4, hz, K.cos_zero, one_pow, mul_one]; rfl
  have inv : area m y * diagonal (u s F) = 1 := by rw [value]; exact unit s F hs hf
  constructor
  · refine ⟨fun i j => (reg i j).ok, Eventually.of_forall fun _ => isSymm_diagonal _, ?_⟩
    apply left_ne_zero_of_mul
    rw [← det_mul, inv, det_one]; exact one_ne_zero
  have d1 : dm (area m) y = Diag.delta 2 d' := by
    funext k; ext i j
    change D k _ y = _
    rw [(reg i j).d, Diag.delta, diagonal_apply]
    split <;> simp
  have d2 : ddm (area m) y = Diag.hess h' := by
    funext k l; ext i j
    change D k (D l _) y = _
    rw [(reg i j).dd, Diag.hess, diagonal_apply]
    by_cases e : i = j <;> simp [e]
  rw [ricci, inv_eq_right_inv inv, d1, d2, value]
  change f m s ≠ 0 at hf
  change s ≠ 0 at hs
  exact contract s (f m s) (f₁ m s) (f₂ m s) _ hs hf
    (by unfold f₁ f₂; field_simp; ring) (by unfold f f₁; field_simp; ring)

end Area

/-! ## Moving radius and linearizing -/

variable [Cal.ZoomTheory]

def affine (m t k : K) : K := t + m*k

def shift (s v : K → K) (m : K) (x : KV 4) : KV 4 :=
  fun i => if i = 2 then affine m (s (x 2)) (v (x 2)) else x i

def diagFamily (w m t d : K) : KMat 4 4 :=
  diag4 (-f m t) (d^2 / f m t) (t^2) w

def family (s v : K → K) (m : K) (x : KV 4) : KMat 4 4 :=
  diagFamily (K.cos (x 3)) m (affine m (s (x 2)) (v (x 2)))
    (affine m (dot s (x 2)) (dot v (x 2)))

variable {s v : K → K} {x : KV 4}

lemma shift_nice (hs : niceAt s (x 2)) (hv : niceAt v (x 2)) (m) :
    niceV (shift s v m) x := by
  intro i
  unfold shift
  by_cases h : i = 2
  · simp only [ite_eq_left h]
    exact (hs.add ((niceAt.const m).mul hv)).comp_spatial (nice_proj 2)
  simp only [ite_eq_right h]
  exact nice_proj i

lemma jac_shift (hs : niceAt s (x 2)) (hv : niceAt v (x 2)) (m) :
    Jac (shift s v m) x =
      diagonal ![1,1,affine m (dot s (x 2)) (dot v (x 2)),1] := by
  ext i j
  change D j (fun y => shift s v m y i) x = _
  unfold shift
  rw [diagonal_apply]
  by_cases e : i = 2
  · simp only [ite_eq_left e, affine]
    rw [D_comp_scalar (hs.add ((niceAt.const m).mul hv)) (nice_proj _), D_proj,
      dot_add hs ((niceAt.const m).mul hv), dot_mul (.const _) hv, dot_const]
    simp [e, @eq_comm _ j 2]
  simp only [ite_eq_right e, D_proj, @eq_comm _ j i]
  rcases Area.cases4 i with rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction

lemma pull_eq (hs : niceAt s (x 2)) (hv : niceAt v (x 2)) (m) :
    EE.Spot.pull (shift s v m) (area m) x = family s v m x := by
  rw [EE.Spot.pull, jac_self, jac_shift hs hv, EE.pull, area, family, diagFamily, diag4, diag4,
    diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rcases Area.cases4 i with rfl|rfl|rfl|rfl <;> simp [shift]
  ring

lemma family_exact [ElemTheory] [EE.Theory] {m} (hs : niceAt s (x 2)) (hv : niceAt v (x 2))
    (ha : affine m (s (x 2)) (v (x 2)) ≠ 0)
    (hd : affine m (dot s (x 2)) (dot v (x 2)) ≠ 0)
    (hf : f m (affine m (s (x 2)) (v (x 2))) ≠ 0)
    (hz : x 3 = 0) :
    IsMetricAt (family s v m) x ∧
      ricci (family s v m) x = (-3 : K) • family s v m x := by
  obtain ⟨g, field⟩ := Area.exact_value (y := shift s v m x) ha hf hz
  have chart : IsChartAt (shift s v m) x := by
    refine ⟨shift_nice hs hv m, ?_⟩
    rw [jac_shift hs hv, det_diagonal, Fin.prod_univ_four]
    simpa using hd
  have reg := g.pull chart
  have e : EE.Spot.pull (shift s v m) (area m) =ᶠ[hood x] family s v m := by
    have t := (nice_proj (x := x) 2).tendsto
    filter_upwards [t.eventually hs.eventually, t.eventually hv.eventually] with y hy hy'
    exact pull_eq hy hy' _
  refine ⟨reg.congr e, ?_⟩
  rw [ricci, ← dm_congr reg.nice e, ← ddm_congr reg.nice e, ← pull_eq hs hv,
      ← ricci, chart.ricci_pull g]
  rw [EE.Spot.pull, field, EE.Spot.pull]
  simp [EE.pull]

lemma family_nice [ElemTheory] (hs : niceAt s (x 2)) (hv : niceAt v (x 2))
    (ha : s (x 2) ≠ 0) :
    niceJointM (family s v) 0 x := by
  have r := nice_proj (x := x) 2
  have t : niceJoint (fun m (_ : KV 4) => m) (0 : K) x := niceAt.id.toJoint
  have a : niceJoint (fun m y => affine m (s (y 2)) (v (y 2))) 0 x :=
    (hs.comp_spatial r).toJoint.add (t.mul (hv.comp_spatial r).toJoint)
  have d := (hs.diff.comp_spatial r).toJoint.add (t.mul (hv.diff.comp_spatial r).toJoint)
  have b : niceJoint (fun m y => f m (affine m (s (y 2)) (v (y 2)))) 0 x :=
    ((niceJoint.const _).add (a.pow _)).sub
      (((niceJoint.const _).mul t).div a (by simpa [affine] using ha))
  have c : niceAt K.cos (x 3) := niceAt_zoom.mpr ⟨_, hol_cos _⟩
  intro i j
  unfold family diagFamily diag4
  simp only [diagonal_apply]
  by_cases e : i = j
  swap; · simp only [ite_eq_right e]; exact niceJoint.const _
  simp only [ite_eq_left e]
  rcases Area.cases4 i with rfl|rfl|rfl|rfl
  · exact b.neg
  · exact (a.pow 2).mul ((c.comp_spatial (nice_proj _)).toJoint.pow 2)
  · exact (d.pow 2).div b (by simp [affine, f]; positivity)
  · exact a.pow 2

def variation (s v : K → K) (x : KV 4) := dotM (fun m => family s v m x) 0

lemma concrete [ElemTheory] [EE.Theory] (hs : niceAt s (x 2)) (hv : niceAt v (x 2))
    (ha : s (x 2) ≠ 0) (hd : dot s (x 2) ≠ 0) (hz : x 3 = 0) :
    linRicci (family s v 0) (variation s v) x = (-3 : K) • variation s v x := by
  have a (b d : K) : niceAt (fun m => affine m b d) 0 :=
    (niceAt.const _).add (.mul .id (.const _))
  have p : affine 0 (s (x 2)) (v (x 2)) ≠ 0 := by simpa [affine] using ha
  have q : affine 0 (dot s (x 2)) (dot v (x 2)) ≠ 0 := by simpa [affine] using hd
  have u : f 0 (affine 0 (s (x 2)) (v (x 2))) ≠ 0 := by simp [f]; positivity
  have b : niceAt (fun m => f m (affine m (s (x 2)) (v (x 2)))) 0 :=
    ((niceAt.const _).add ((a _ _).pow _)).sub
      (((niceAt.const _).mul .id).div (a _ _) p)
  have e : (fun m => ricci (family s v m) x) =ᶠ[hoodAt 0]
      fun m => (-3 : K) • family s v m x := by
    filter_upwards [(a _ _).eventually_ne p, (a _ _).eventually_ne q, b.eventually_ne u]
      with m hm kd kf
    exact (family_exact hs hv hm kd kf hz).2
  have det := (family_exact hs hv p q u hz).1.det_ne
  have ok := family_nice hs hv ha
  unfold variation
  rw [← dot_ricci ok det, dotM_congr (niceJoint_ricci ok det).time e,
    dotM_smul (.const _) ok.time, dot_const, zero_smul, zero_add]

lemma tangent (w : K) {s : K} (v d k : K) (hs : s ≠ 0) :
    dotM (fun m => diagFamily w m (affine m s v) (affine m d k)) 0 =
      diag4 (-(2*s*v - 2/s))
        ((2*d*k*(1+s^2) - d^2*(2*s*v - 2/s)) / (1+s^2)^2)
        (2*s*v) w := by
  have a (b c : K) : niceAt (fun m => affine m b c) 0 :=
    (niceAt.const _).add (.mul .id (.const _))
  have z (b c : K) : affine 0 b c = b := by simp [affine]
  have t (b c : K) : dot (fun m => affine m b c) 0 = c := by
    unfold affine
    rw [dot_add (.const _) (.mul .id (.const _)), dot_mul .id (.const _), dot_id]
    simp [dot_const]
  have p (b c : K) : dot (fun m => (affine m b c)^2) 0 = 2 * b * c := by
    rw [dot_pow (a _ _), t, z]
    simp
  let F := fun m => f m (affine m s v)
  have ha := a s v
  have ne : affine 0 s v ≠ 0 := by rwa [z]
  have l : niceAt (fun m => 2*m) (0 : K) := (niceAt.const _).mul .id
  have b := (niceAt.const 1).add (ha.pow 2)
  have n : niceAt F 0 := b.sub (l.div ha ne)
  have f0 : F 0 = 1 + s^2 := by simp [F, f, z]
  have pf : dot F 0 = 2*s*v - 2/s := by
    unfold F f
    rw [dot_sub b (l.div ha ne), dot_add (.const _) (ha.pow _), p, dot_div l ha ne,
        t, dot_mul (.const _) .id, dot_id, z, dot_const, dot_const]
    field_simp; ring
  ext i j
  rw [dotM_apply]
  simp only [diagFamily, diag4, diagonal_apply]
  by_cases e : i = j
  swap; · simp [e, dot_const]
  simp only [ite_eq_left e]
  rcases Area.cases4 i with rfl|rfl|rfl|rfl
  · change dot (fun m => -F m) 0 = -_
    rw [dot_neg n, pf]
  · change dot (fun m => (affine m s v)^2 * w^2) 0 = _ * _
    rw [dot_mul (ha.pow _) (.const _), p, dot_const, mul_zero, add_zero]
  · change dot (fun m => (affine m d k)^2 / F m) 0 = _ / _
    rw [dot_div ((a _ _).pow _) n (by rw [f0]; positivity), p, pf, z, f0]
  · exact p s v

/-! ## The disk coordinate and FG gauge

Use the given function `v` of disk radius `r` to vary
area radius `S` by `v/Z`. Compact variation has
time, radial and angular coefficients `T, B, U`, scaled
here by `r` for regularity. (`U` with Euclidean metric.)
-/

def A (r : K) := 2 / (1 + r^2)
def Z (r : K) := A r - 1
def S (r : K) := r * A r / Z r
def velocity (v : K → K) (r : K) := v r / Z r
def T (v : K → K) (r : K) :=
  2 * Z r ^ 3 / A r - 2 * r^2 * A r * v r
def B (v : K → K) (r : K) :=
  2 * A r * Z r ^ 3 + 2 * r * A r * Z r * dot v r
def U (v : K → K) (r : K) :=
  2 * A r * v r

omit [Cal.ZoomTheory] in lemma Apos (r) : 0 < A r := by unfold A; positivity

lemma niceA (r) : niceAt A r :=
  (niceAt.const _).div ((niceAt.const _).add (niceAt.id.pow _)) (by positivity)

lemma dotA (r) : dot A r = -(r * A r ^ 2) := by
  unfold A
  rw [dot_div (.const _) ((niceAt.const _).add (niceAt.id.pow _)) (by positivity),
    dot_add (.const _) (niceAt.id.pow _), dot_pow niceAt.id, dot_id]
  simp [dot_const]; field_simp

lemma niceZ (r) : niceAt Z r := (niceA r).sub (.const _)

lemma dotZ (r) : dot Z r = -(r * A r ^ 2) := by
  unfold Z; rw [dot_sub (niceA r) (.const _), dot_const, sub_zero, dotA]

variable {r : K}

lemma dotS (h : Z r ≠ 0) : dot S r = A r / Z r ^ 2 := by
  unfold S
  rw [dot_div (niceAt.id.mul (niceA r)) (niceZ r) h, dot_mul .id (niceA r),
    dotA, dotZ, dot_id]
  congr 1; unfold Z A; field_simp; ring

omit [Cal.ZoomTheory] in
lemma eqS (h : Z r ≠ 0) : 1 + S r ^ 2 = 1 / Z r ^ 2 := by
  unfold S; field_simp; unfold Z A; field_simp; ring

omit [Cal.ZoomTheory] in
lemma scale4 (k a b c w : K) : k • diag4 a b c w = diag4 (k*a) (k*b) (k*c) w := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, diag4, diag4, diagonal_apply, diagonal_apply]
  split
  swap; · exact mul_zero _
  rcases Area.cases4 i with rfl|rfl|rfl|rfl
  all_goals first | rfl | exact (mul_assoc ..).symm

lemma base_polar (h : Z (x 2) ≠ 0) (v) :
    (Z (x 2) ^ 2)⁻¹ • diag4 (-1) (A (x 2)^2) (x 2 ^ 2 * A (x 2)^2) (K.cos (x 3)) =
      family S (velocity v) 0 x := by
  rw [family, diagFamily, dotS h, scale4]
  simp only [affine, f, zero_mul, add_zero, eqS h, mul_zero, zero_div, sub_zero]
  congr 1
  · ring
  · field_simp
  · unfold S; field_simp

lemma mass_polar (h : Z (x 2) ≠ 0) (hr : x 2 ≠ 0) (hv : niceAt v (x 2)) :
    (Z (x 2) ^ 2)⁻¹ • (x 2)⁻¹ •
        diag4 (T v (x 2)) (B v (x 2)) (x 2 ^ 2 * U v (x 2)) (K.cos (x 3)) =
      variation S (velocity v) x := by
  have a := (Apos (x 2)).ne'
  have n : S (x 2) ≠ 0 := div_ne_zero (mul_ne_zero hr a) h
  unfold variation family velocity
  rw [tangent _ _ _ _ n, dotS h, eqS h, dot_div hv (niceZ _) h, dotZ, scale4, scale4]
  congr 1
  · unfold S T; field_simp; ring
  · unfold S B; field_simp; ring
  · unfold S U; field_simp

lemma concrete_disk [ElemTheory] [EE.Theory] (h : Z (x 2) ≠ 0)
    (hr : x 2 ≠ 0) (hv : niceAt v (x 2)) (hz : x 3 = 0) :
    linRicci (family S (velocity v) 0) (variation S (velocity v)) x =
      (-3 : K) • variation S (velocity v) x :=
  concrete ((niceAt.id.mul (niceA _)).div (niceZ _) h) (hv.div (niceZ _) h)
    (div_ne_zero (mul_ne_zero hr (Apos _).ne') h)
    (by rw [dotS h]; exact div_ne_zero (Apos _).ne' (pow_ne_zero _ h)) hz

variable [AxK.Theory]

section
omit [Cal.ZoomTheory]
def sqr (v : KV 4) := vecMulVec v v

def tensor (t b u : K) (n : KV 4) :=
  (t - u) • sqr dt + (b - u) • sqr n + u • 1

omit [AxK.Theory] in
lemma pull_sqr (J : KMat 4 4) (v) :
    Jᵀ * sqr v * J = sqr (Jᵀ *ᵥ v) := by
  simp [sqr, mul_vecMulVec, vecMulVec_mul, mulVec_transpose]

omit [AxK.Theory] in
lemma polar_gram (x) :
    (polarJac x)ᵀ * polarJac x =
      diagonal ![1, x 2 ^ 2 * K.cos (x 3) ^ 2, 1, x 2 ^ 2] := by
  have a := K.sin_sq_add_cos_sq (x 1)
  have b := K.sin_sq_add_cos_sq (x 3)
  ext i j
  simp only [mul_apply, Fin.sum_univ_four, diagonal_apply, transpose_apply, polarJac]
  rcases Area.cases4 i with rfl|rfl|rfl|rfl <;> rcases Area.cases4 j with rfl|rfl|rfl|rfl <;>
    simp
  · linear_combination (x 2 * K.cos (x 3))^2 * a
  · ring
  · ring
  · ring
  · linear_combination K.cos (x 3)^2 * a + b
  · linear_combination -(x 2 * K.cos (x 3) * K.sin (x 3)) * a
  · ring
  · linear_combination -(x 2 * K.cos (x 3) * K.sin (x 3)) * a
  · linear_combination (x 2 * K.sin (x 3))^2 * a + x 2 ^ 2 * b

omit [AxK.Theory] in
lemma sqr_single (i) : sqr (Pi.single i 1) = diagonal (Pi.single i 1) := by
  ext a b; rw [sqr, vecMulVec_apply, diagonal_apply]
  by_cases e : a = i
  · subst a; simp [Pi.single_apply, @eq_comm _ b i]
  simp [Pi.single_apply, e]

lemma polar_tensor (t b u) (hx : x ∈ polarDom) :
    EE.pull (polarJac x) (tensor t b u (dr (polar x))) =
      diag4 t b (x 2 ^ 2 * u) (K.cos (x 3)) := by
  have key (i : Fin 4) (e : i = 0 ∨ i = 2) :
      (polarJac x)ᵀ *ᵥ (polarJac x *ᵥ Pi.single i 1) = Pi.single i 1 := by
    funext j
    rw [mulVec_mulVec, polar_gram, mulVec_diagonal]
    by_cases h : j = i
    · subst j; rcases e with rfl|rfl <;> simp
    simp [h]
  have t0 : dt = polarJac x *ᵥ Pi.single 0 1 := by
    rw [mulVec_single_one]
    funext i; fin_cases i <;> rfl
  have r0 : dr (polar x) = polarJac x *ᵥ Pi.single 2 1 := by
    rw [dr, srad_polar hx, polar, ksp_ktx, inv_smul_smul₀ hx.1.ne', mulVec_single_one]
    funext i; fin_cases i <;> rfl
  rw [EE.pull, tensor, t0, r0]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, pull_sqr,
    key 0 (.inl rfl), key 2 (.inr rfl), sqr_single, mul_one, polar_gram]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diag4, diagonal_apply]
  split
  swap; · simp
  rcases Area.cases4 i with rfl|rfl|rfl|rfl <;> simp <;> ring

def round (r : K) (n : KV 4) := tensor (-1) (A r ^ 2) (A r ^ 2) n
def mass (v : K → K) (r : K) (n : KV 4) := tensor (T v r) (B v r) (U v r) n

def disk (x : KV 4) :=
  (Z (srad x) ^ 2)⁻¹ • round (srad x) (dr x)

def variationDisk (v : K → K) (x : KV 4) :=
  (Z (srad x) ^ 2)⁻¹ • (srad x)⁻¹ • mass v (srad x) (dr x)

def EqJac (g h : KV 4 → KMat 4 4) (x : KV 4) : Prop :=
  linRicci g h x = (-3 : K) • h x

omit [AxK.Theory] in
lemma pull_scale (J : KMat 4 4) (k : K) (h) : EE.pull J (k • h) = k • EE.pull J h := by
  simp [EE.pull]

end
variable [EE.Theory]

omit [AxK.Theory] in
lemma under_chart {f} {g h a b : KV 4 → KMat 4 4} (c : IsChartAt f x)
    (m : IsMetricAt g (f x)) (n : IsSymmAt h (f x))
    (p : EE.Spot.pull f g =ᶠ[hood x] a) (q : EE.Spot.pull f h =ᶠ[hood x] b) :
    EqJac g h (f x) ↔ EqJac a b x := by
  have i := (m.pull c).nice
  have j := (n.pull c.nice).nice
  have u : IsUnit (Jac f x) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr c.det_ne)
  have t : IsUnit (Jac f x)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_iff_ne_zero.mpr c.det_ne
  have inj : Function.Injective (EE.pull (Jac f x)) :=
    fun _ _ e => t.mul_left_cancel (u.mul_right_cancel e)
  unfold EqJac
  rw [linRicci.eq_def a, ← dm_congr i p, ← ddm_congr i p, ← dm_congr j q, ← ddm_congr j q,
    ← hood_self p,
    ← hood_self q,
    ← linRicci, c.linRicci_pull m n, EE.Spot.pull, EE.Spot.pull, ← pull_scale,
    jac_self, inj.eq_iff]

lemma equator [ElemTheory] (h : Z (x 2) ≠ 0) (hr : 0 < x 2)
    (hv : niceAt v (x 2)) (hz : x 3 = 0)
    (m : IsMetricAt disk (polar x)) (n : IsSymmAt (variationDisk v) (polar x)) :
    EqJac disk (variationDisk v) (polar x) := by
  have c : IsChartAt polar x := by
    refine ⟨niceV_zoom.mpr ⟨_, hol_polar _⟩, ?_⟩
    rw [jac_polar, det_polarJac, hz, K.cos_zero]
    simpa using hr.ne'
  have ev : ∀ᶠ y in hood x, y ∈ polarDom ∧ Z (y 2) ≠ 0 ∧ niceAt v (y 2) := by
    have a := nice_proj (x := x) 2
    have b := nice_proj (x := x) 3
    have u : 0 < K.pi/2 := half_pos K.pi_pos
    have l := ((nice_const (K.pi/2)).add b).eventually_pos (by simpa [hz] using u)
    have r := ((nice_const (K.pi/2)).sub b).eventually_pos (by simpa [hz] using u)
    filter_upwards [a.eventually_pos hr, l, r,
      ((niceZ _).comp_spatial a).eventually_ne h, a.tendsto.eventually hv.eventually]
      with y hy l' r' hn hn'
    exact ⟨⟨hy, abs_lt.mpr ⟨neg_lt_iff_pos_add'.mpr l', sub_pos.mp r'⟩⟩, hn, hn'⟩
  refine (under_chart c m n ?_ ?_).mpr (concrete_disk h hr.ne' hv hz)
  · filter_upwards [ev] with y hy
    rw [EE.Spot.pull, jac_self, jac_polar, disk, round, srad_polar hy.1, pull_scale,
      polar_tensor _ _ _ hy.1]
    exact base_polar hy.2.1 _
  · filter_upwards [ev] with y hy
    rw [EE.Spot.pull, jac_self, jac_polar, variationDisk, mass, srad_polar hy.1,
      pull_scale, pull_scale, polar_tensor _ _ _ hy.1]
    exact mass_polar hy.2.1 hy.1.1.ne' hy.2.2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Sphere
