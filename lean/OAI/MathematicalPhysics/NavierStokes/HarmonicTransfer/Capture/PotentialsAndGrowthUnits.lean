module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Weight
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LoopCone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic

/-!
# Potentials and growth units

Meridian coordinates `(a,z)`, with `a` the squared transverse radius over 2.
The normalized zonal mode of velocity degree b is a gradient.
We'll use ascent of its potential to help pay for large velocity gradients.
We do this even when the leading meridian velocity is slightly strained:
choosing how slight is the first early choice in this argument
(`Tolerance` for the strictness of ascent, via compactness on the **real** annulus).

Finally: basic estimates in shell units via homogeneity or axis derivatives.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField Meridian
variable [Scale]

open scoped FastNormed FastCol FastAv

abbrev Pt := Avg.Pair
export Cap (Profile da dz)
abbrev D (f : Profile) (x v : Pt) := dirDerivWithin univ v f x

def dil (r : 𝓡) (x : Pt) : Pt := (r ^ 2 * x.1, r * x.2)

lemma dil_cd (r : 𝓡) (x v : Pt) : HasRegularDerivAlongAt x v (dil r) (dil r v) := by
  unfold dil
  jets
  simp

lemma dd (f : Profile) (x v : Pt) :
    D f x v = da f x * v.1 + dz f x * v.2 :=
  (dirDerivWithin_plane univ f v.1 v.2).trans (congrArg₂ _ (mul_comm ..) (mul_comm ..))

lemma d_mulA {f : Profile} {x} (h : RegularAt f x) (v : Pt) :
    D (fun y => y.1 * f y) x v = v.1 * f x + x.1 * D f x v :=
  (HasRegularDerivAlongAt.id.fst.mul (h.cdat v)).eqn

lemma dil_d {f : Profile} {k : ℕ} (h : Regular f)
    (e : ∀ r y, f (dil r y) = r ^ k * f y) (r : 𝓡) (x v : Pt) :
    D f (dil r x) (dil r v) = r ^ k * D f x v := by
  rw [D, ← ((dil_cd r x v).after f (h.regAt univ_mem)).eqn]
  rw [funext (e r), ((HasRegularDerivAlongAt.const _).mul ((h.regAt univ_mem).cdat v)).eqn]
  simp [D]

section
variable (b : ℕ)

/-- Potential of velocity `lead`. -/
def pot : Profile := (zpot 𝓡 b).eval

/-- The stream profile (stream divided by `a`). -/
def top : Profile := (zon 𝓡 b).eval

lemma pot_dil (r x) : pot b (dil r x) = r ^ (b + 1) * pot b x := Bin.eval_scale ..
lemma top_dil (r x) : top b (dil r x) = r ^ b * top b x := Bin.eval_scale ..

private lemma bin_av {k} {p : Bin k 𝓡} (h : Limited p) : AvReg p.eval := by
  have t := Bin.avReg_eval.comp (.prod (.const h) .id)
  exact t

lemma top_av : AvReg (top b) := bin_av (limited_zon b)

lemma pot_regular : Regular (pot b) := by unfold pot Bin.eval; fun_prop
lemma top_regular : Regular (top b) := by unfold top Bin.eval; fun_prop

lemma lead_eq (x) :
    lead b x = (2 * x.1 * da (pot b) x, dz (pot b) x) := by
  unfold lead ham
  simp only [pot, da, dz, dirDerivWithin_univ]
  rw [zpot_axial, zpot_radial, ← dirDerivWithin_univ, ← top]
  rw [← D, d_mulA ((top_regular b).regAt univ_mem)]
  simp [D, dirDerivWithin_univ]
  ring

/-- Change in potential. Equals squared Euclidean speed. -/
def heat (x : Pt) := D (pot b) x (lead b x)

/-- Change in squared radius over 2. -/
def turn (x : Pt) := (lead b x).1 + x.2 * (lead b x).2

lemma heat_eq (x) :
    heat b x = dz (pot b) x ^ 2 + 2 * x.1 * da (pot b) x ^ 2 := by
  rw [heat, dd, lead_eq]
  ring

lemma turn_eq (x) : turn b x = (b + 1 : 𝓡) * pot b x := by
  rw [turn, lead_eq]
  simp only [pot, da, dz, dirDerivWithin_univ]
  simpa using (zpot 𝓡 b).euler x.1 x.2

lemma scale_top (x) : D (top b) x (2 * x.1, x.2) = b * top b x := by
  rw [dd, mul_comm (da ..), mul_comm (dz ..)]
  simp only [top, da, dz, dirDerivWithin_univ]
  exact (zon 𝓡 b).euler x.1 x.2

lemma heat_nonneg {x} (ha : 0 ≤ x.1) : 0 ≤ heat b x := by
  rw [heat_eq]
  positivity

lemma turn_le {x} (ha : 0 ≤ x.1) :
    turn b x ^ 2 ≤ (2 * x.1 + x.2 ^ 2) * heat b x := by
  rw [turn, lead_eq, heat_eq]
  dsimp
  linear_combination
    mul_nonneg (show 0 ≤ 2 * x.1 by positivity) (sq_nonneg (dz (pot b) x - x.2 * da (pot b) x))

/-- Change in potential when the wind is strained. -/
def heatD (d : 𝓡) (y : Pt) := D (pot b) y (strainedLead b d y)

lemma heatD_one (x) : heatD b 1 x = heat b x := by
  simp [heatD, strainedLead, strain, heat]

end

lemma strain_inv {d : 𝓡} (hd : d ≠ 0) (y) :
    strain d⁻¹ (strain d y) = y := by simp [strain, hd]

lemma strain_add (d : 𝓡) (x y) :
    strain d (x + y) = strain d x + strain d y := by ext <;> simp [strain, mul_add]

lemma strain_smul (d k : 𝓡) (y) :
    strain d (k • y) = k • strain d y := by ext <;> simp [strain, mul_left_comm]

lemma strain_dil (d r y) : strain d (dil r y) = dil r (strain d y) :=
  Prod.ext (mul_left_comm ..) (mul_left_comm ..)

lemma dil_cancel {r} (h : r ≠ (0 : 𝓡)) (x) : dil r (dil r⁻¹ x) = x := by
  simp [dil, h]

section
variable (b : ℕ)

lemma top_axis (z) : top b (0, z) = z ^ b := by rw [top, Bin.eval_axis]; simp [zon, zonCoeff]

lemma lead_dil {r : 𝓡} (h : r ≠ 0) (x) :
    lead b (dil r x) = (r ^ b / r) • dil r (lead b x) := by
  have i := dil_d (pot_regular b) (pot_dil b) r x (1, 0)
  have j := dil_d (pot_regular b) (pot_dil b) r x (0, 1)
  rw [dd, dd] at i j
  simp only [dil, mul_zero, mul_one, add_zero, zero_add, pow_succ r b] at i j
  rw [lead_eq, lead_eq]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dil]
    linear_combination (norm := (field_simp; ring)) 2 * x.1 * i
  · simp only [Prod.smul_snd, smul_eq_mul, dil]
    linear_combination (norm := (field_simp; ring)) j / r

lemma strained_dil {r : 𝓡} (h : r ≠ 0) (d x) :
    strainedLead b d (dil r x) = (r ^ b / r) • dil r (strainedLead b d x) := by
  unfold strainedLead
  rw [strain_dil, lead_dil b h, strain_smul, strain_dil]

lemma heatD_dil {r : 𝓡} (h : r ≠ 0) (d x) :
    heatD b d (dil r x) = (r ^ b) ^ 2 * heatD b d x := by
  simp only [heatD]
  rw [strained_dil b h, D, dirDerivWithin_smul_dir, smul_eq_mul, ← D,
    dil_d (pot_regular b) (pot_dil b), pow_succ]
  field_simp

end

/-! ## Stability of the strict potential test -/

/-- A margin guaranteed on a fixed annulus, under small axial strain. -/
def Tolerance (b : ℕ) (ε : ℝ) : Prop :=
  (0 < fixed ε ∧ fixed ε ≤ (1 : 𝓡) / 2) ∧
  (∀ d, |d - 1| ≤ fixed ε →
      ∀ y : Pt, 0 ≤ y.1 → 2 * y.1 + y.2 ^ 2 ∈ Ioo (1 / 2) 2 →
        fixed ε ≤ heatD b d y)

section
omit [Scale]

private def annulus : Set (ℝ × ℝ) :=
  {y | 0 ≤ y.1 ∧ 2 * y.1 + y.2 ^ 2 ∈ Icc (1 / 2) 2}

private lemma compact_annulus : IsCompact annulus := by
  have box : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  refine box.of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_Icc.preimage
      (show Continuous (fun y : ℝ × ℝ => 2 * y.1 + y.2 ^ 2) by fun_prop))) ?_
  intro y hy
  have hi := hy.2.2
  refine ⟨⟨hy.1, by linarith [sq_nonneg y.2]⟩, abs_le.mp
    ((sq_le_sq.mp (by linarith [hy.1] : y.2 ^ 2 ≤ 2 ^ 2)).trans (abs_of_pos zero_lt_two).le)⟩

/-- Real formula for `heatD`. -/
private def checkTop (b : ℕ) (d : ℝ) (y : ℝ × ℝ) :=
  let g := fderiv ℝ (zpot ℝ b).eval
  let x := (d⁻¹ * y.1, d * y.2)
  g y (1, 0) * (d * (2 * x.1 * g x (1, 0))) +
    g y (0, 1) * (d⁻¹ * g x (0, 1))

private lemma margin {b : ℕ} (he : Even b) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Icc (1 / 2 : ℝ) 2 ×ˢ annulus,
      r ≤ max |p.1 - 1| (checkTop b p.1 p.2) := by
  let S := Icc (1 / 2 : ℝ) 2 ×ˢ annulus
  have c : ContinuousOn (fun p => max |p.1 - 1| (checkTop b p.1 p.2)) S := by
    have hg := ((zpot ℝ b).contDiff (n := 1)).continuous_fderiv one_ne_zero
    have hd : ∀ p ∈ S, p.1 ≠ 0 := fun p hp => ne_of_gt (lt_of_lt_of_le (by norm_num) hp.1.1)
    apply ContinuousOn.sup
    · fun_prop
    have x := ((continuous_fst.continuousOn.inv₀ hd).mul
      continuous_snd.fst.continuousOn).prodMk
      (continuous_fst.mul continuous_snd.snd).continuousOn
    have y (v) := (hg.clm_apply (continuous_const (y := v))).comp_continuousOn
      (continuous_snd.continuousOn (s := S))
    have X (v) := (hg.clm_apply (continuous_const (y := v))).comp_continuousOn x
    exact ((y _).mul (continuous_fst.continuousOn.mul
      ((continuousOn_const.mul x.fst).mul (X _)))).add
      ((y _).mul ((continuous_fst.continuousOn.inv₀ hd).mul (X _)))
  refine (isCompact_Icc.prod compact_annulus).exists_forall_le' c ?_
  rintro ⟨d, y⟩ hy
  change 0 < max |d - 1| _
  by_cases e : d = 1
  · apply lt_max_of_lt_right
    subst d
    have hz := zpot_nondeg_real he hy.2.1 (lt_of_lt_of_le (by norm_num) hy.2.2.1)
    simp [checkTop]
    linear_combination hz
  · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr e))

end

private lemma represents_heatD (b : ℕ) {d : 𝓡} (nd : d ≠ 0) {y : Pt} {D₀ Y}
    (rd : Represents D₀ d) (ry : Represents Y y) :
    Represents (fun i => checkTop b (D₀ i) (Y i)) (heatD b d y) := by
  have ri := rd.inv nd
  have rx := (ri.mul ry.fst).prod (rd.mul ry.snd)
  have f := represents_zpot b
  rw [heatD, dd]
  simp only [strainedLead, lead_eq, strain, inv_inv, da, dz, dirDerivWithin_univ, pot]
  exact ((Bin.represents_fderiv_eval f ry (.prod .one .zero)).mul
    (rd.mul ((repTwo.mul rx.fst).mul (Bin.represents_fderiv_eval f rx (.prod .one .zero))))).add
    ((Bin.represents_fderiv_eval f ry (.prod .zero .one)).mul
      (ri.mul (Bin.represents_fderiv_eval f rx (.prod .zero .one))))

private lemma tolerance_of_margin {b : ℕ} {r ε : ℝ}
    (h : ∀ p ∈ Icc (1 / 2 : ℝ) 2 ×ˢ annulus,
      r ≤ max |p.1 - 1| (checkTop b p.1 p.2))
    (pos : 0 < ε) (small : ε < 1 / 2) (below : ε < r) : Tolerance b ε := by
  have half := Represents.one.div repTwo two_ne_zero
  have a : fixed ε < 1 / 2 := (fixed_lt.mpr small).trans_eq ((represents_fixed _).eq half)
  refine ⟨⟨by simpa using fixed_lt.mpr pos, a.le⟩, fun d hd y hy hr => ?_⟩
  have one : 1 / 2 < d := by linarith [(abs_le.mp hd).1]
  have two : d < 2 := by linarith [(abs_le.mp hd).2]
  have nd := ((half_pos zero_lt_one).trans one).ne'

  -- Lift the test on the annulus; truncate `a` nonnegative.
  have rd := represents_reprSeq d
  let u i := (max (reprSeq y.1 i) 0, reprSeq y.2 i)
  have ry : Represents u y := by
    have f := (represents_reprSeq y.1).max Represents.zero
    rw [max_eq_left hy] at f
    exact f.prod (represents_reprSeq y.2)
  have s := (repTwo.mul ry.fst).add (ry.snd.pow 2)
  apply le_of_not_gt
  intro bad
  refine (fixed_lt.mpr below).not_ge (le_trans ?_ (max_le hd bad.le))
  apply (represents_fixed r).le ((rd.sub Represents.one).abs.max (represents_heatD b nd rd ry))
  filter_upwards [half.lt rd one, rd.lt repTwo two, half.lt s hr.1, s.lt repTwo hr.2]
    with i ha hb hc hd'
  exact h (reprSeq d i, u i) ⟨⟨ha.le, hb.le⟩, le_max_right .., hc.le, hd'.le⟩

omit [Scale] in
lemma tolerance (b : ℕ) : ∃ ε > 0, Even b → ∀ [Scale], Tolerance b ε := by
  by_cases bad : ¬ Even b
  · exact ⟨1, zero_lt_one, fun e => (bad e).elim⟩
  obtain ⟨r, pos, h⟩ := margin (not_not.mp bad)
  obtain ⟨ε, he, ha⟩ := exists_between (lt_min (half_pos zero_lt_one) pos)
  exact ⟨ε, he, fun _ {_} =>
    tolerance_of_margin h he ((lt_min_iff.mp ha).1) ((lt_min_iff.mp ha).2)⟩

/-! ## A calculus of estimates on meridian shells -/

def shell (r : 𝓡) : Set Pt := {x | x.1 ≼ₐ r ^ 2 ∧ x.2 ≼ₐ r}

/-- Cost of full jet at `x` in units `(r²,r)`. -/
abbrev Gust (r : 𝓡) (x : Pt) (f : Profile) (A : 𝓡) := VJet .arch (shell r) f x A

section
variable {r A B : 𝓡} {x v : Pt} {f : Profile}

lemma gust_const (r x k) : Gust r x (fun _ => k) k :=
  .const (VScale.scalar.mpr (Arch.refl _))

private lemma ball_iff {a b : 𝓡} : a ∈ VScale.arch.ball b ↔ a ≼ₐ b := by
  rw [VScale.mem_ball, VScale.scalar]

lemma gust_fst (h : x ∈ shell r) : Gust r x Prod.fst (r ^ 2) :=
  vJet_fst (ball_iff.mpr h.1) (fun _ hv => ball_iff.mpr hv.1)

lemma gust_snd (h : x ∈ shell r) : Gust r x Prod.snd r :=
  vJet_snd (ball_iff.mpr h.2) (fun _ hv => ball_iff.mpr hv.2)

lemma Gust.val (h : Gust r x f A) : f x ≼ₐ A := h.scalar

lemma Gust.raise (h : Gust r x f A) (hle : A ≼ₐ B) : Gust r x f B := h.mono hle

lemma Gust.first (h : Gust r x f A) (hr : r ≠ 0) : Gust r x (da f) (A / r ^ 2) := by
  rw [da, div_eq_inv_mul]
  apply h.offset.dirDerivWithin_span
  rw [show ((1, 0) : Pt) = (r ^ 2)⁻¹ • ((r ^ 2, 0) : Pt) by simp [hr]]
  exact .smul (Arch.refl _) ⟨Arch.refl _, Arch.zero _⟩

lemma Gust.second (h : Gust r x f A) (hr : r ≠ 0) : Gust r x (dz f) (A / r) := by
  rw [dz, div_eq_inv_mul]
  apply h.offset.dirDerivWithin_span
  rw [show ((0, 1) : Pt) = r⁻¹ • ((0, r) : Pt) by simp [hr]]
  exact .smul (Arch.refl _) ⟨Arch.zero _, Arch.refl _⟩

lemma Gust.dir (h : Gust r x f A) (hr : r ≠ 0)
    (hv : v.1 ≼ₐ B * r ^ 2 ∧ v.2 ≼ₐ B * r) : D f x v ≼ₐ A * B := by
  rw [dd]
  ctrop [hr, (h.first hr).val, (h.second hr).val, hv]

lemma Gust.scale (k s : 𝓡) (hx : x ∈ shell r)
    (h : Gust (s * r) (dil s x) f A) : Gust r x (fun y => k * f (dil s y)) (k * A) := by
  refine (gust_const ..).mul (h.comp (f := dil s) ?_)
  have i := ((gust_const r x (s ^ 2)).mul (gust_fst hx)).map.prod
    ((gust_const r x s).mul (gust_snd hx)).map
  refine i.mono ?_
  intro p hp
  rw [shell, mem_ofPred_eq, mul_pow]
  exact ⟨ball_iff.mp hp.1, ball_iff.mp hp.2⟩

/-- Mixed axis derivatives suffice, by linearity in the new direction
and commutation. -/
lemma gust_axes (hr : r ≠ 0) (hf : RegularAt f x)
    (h : ∀ i j, da^[i] (dz^[j] f) x ≼ₐ A / r ^ (2 * i + j)) : Gust r x f A := by
  let a : Pt := (1, 0)
  let z : Pt := (0, 1)
  let test ds i j := cds univ (ds ++ List.replicate i a ++ List.replicate j z) f x
  suffices t : ∀ ds, (∀ d ∈ ds, d ∈ shell r) → ∀ i j,
      test ds i j ≼ₐ A / r ^ (2 * i + j) by
    refine ⟨hf, fun ds hs => VScale.scalar.mpr ?_⟩
    simpa [test] using t ds hs 0 0
  intro ds hs
  induction ds with
  | nil =>
    intro i j
    simpa [test, a, z, Cap.mixed] using h i j
  | cons d ds ih =>
    specialize ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    intro i j
    have e : test (d :: ds) i j = test ds (i + 1) j * d.1 + test ds i (j + 1) * d.2 := by
      unfold test
      rw [List.cons_append, List.cons_append, cds_cons, ← D, dd]
      unfold da dz
      rw [← cds_cons, ← cds_cons, List.replicate_succ, List.replicate_succ]
      rw [hf.cds_perm (List.perm_middle.append_right _), hf.cds_perm List.perm_middle]
      rfl
    rw [e]
    have ha := ih (i + 1) j
    have hz := ih i (j + 1)
    rw [show 2 * (i + 1) + j = 2 * i + j + 2 by omega, pow_add] at ha
    rw [← Nat.add_assoc, pow_succ] at hz
    obtain ⟨u, v⟩ := hs d (.head _)
    ctrop [hr, ha, hz, u, v]

lemma unit_shell (hx : x ∈ shell 1) : Limited x :=
  Limited.prod (limited_real.mpr (by simpa using hx.1)) (limited_real.mpr hx.2)

lemma shrink (hx : x ∈ shell r) : Limited (dil r⁻¹ x) := by
  unfold dil
  exact Limited.prod (by actrop [hx.1]) (by actrop [hx.2])

lemma gust_dil (hx : x ∈ shell r) (hr : r ≠ 0) {k : ℕ} (h : AvReg f)
    (e : ∀ t y, f (dil t y) = t ^ k * f y) : Gust r x f (r ^ k) := by
  have j : Gust (r⁻¹ * r) (dil r⁻¹ x) f 1 := by
    rw [inv_mul_cancel₀ hr]
    exact (h (shrink hx)).vjet.mono_set fun _ hv => unit_shell hv
  simpa [e, ← mul_assoc, inv_pow, hr] using j.scale (r ^ k) r⁻¹ hx

lemma gust_pot (hx : x ∈ shell r) (hr : r ≠ 0) (b) : Gust r x (pot b) (r ^ (b + 1)) :=
  gust_dil hx hr (bin_av (limited_zpot b)) (pot_dil b)

lemma gust_top (hx : x ∈ shell r) (hr : r ≠ 0) (b) : Gust r x (top b) (r ^ b) :=
  gust_dil hx hr (top_av b) (top_dil b)

end

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
