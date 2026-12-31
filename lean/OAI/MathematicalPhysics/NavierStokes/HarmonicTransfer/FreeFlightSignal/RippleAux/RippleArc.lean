module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.Analysis.AsymptoticField.Patches
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Ripple, I: the sample deformation (Paper II A3.4)

Modify in a designated short arc to get sample positions and directions
with independent data (a determinant-polynomial extrapolation).

Also the bump and patching utilities, used again for inserting the much
narrower pulses that actually generate Fourier rank.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Meridian
open scoped FastCol

variable [Scale]

namespace RippleAux
open Filter Function Topology

variable {m : ℕ} {L ε : 𝓡} {Y X Z : 𝓡 → Plane}

/-! ## Periodic editing -/

abbrev Smooth {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [Model X (fun _ => X₀)] [ModelNorm X (fun _ => X₀)]
    (f : 𝓡 → X) (s : 𝓡) :=
  VJet .poly {1} f s 1

section
variable {F F₀ : Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : 𝓡 → F} {x : 𝓡}

theorem periodic_deriv (h : Periodic f L) : Periodic (deriv f) L := by
  intro x
  rw [← deriv_comp_add_const, funext h]

variable [Model F (fun _ => F₀)]

theorem diff (hr : Regular f) (x : 𝓡) : DifferentiableAt 𝓡 f x :=
  hr.diff.differentiableAt univ_mem

theorem regular_deriv (hr : Regular f) : Regular (deriv f) := by
  rw [deriv_as_dirDerivWithin]
  exact hr.cd uniqueDiffOn_univ 1

variable [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [ModelNorm F (fun _ => F₀)]

omit [NormedSpace ℝ F₀] [ModelNorm F fun _ => F₀] in
theorem jet_deriv {v : VScale} {A : 𝓡} (h : VJet v {1} f x A) :
    VJet v {1} (deriv f) x A := by
  rw [deriv_as_dirDerivWithin]
  exact h.cd rfl

private theorem jet_shift (b : 𝓡) (h : Smooth f (x - b)) :
    Smooth (fun y => f (y - b)) x := by
  simp_rw [sub_eq_neg_add] at h ⊢
  refine ⟨h.reg.comp (by fun_prop), fun ds hd => ?_⟩
  have he : cds univ ds (fun y => f (-b + y)) x = _ :=
    CDR.cds_comp_affine (-b) (.id ..) h.reg.cdr ds
  rw [he]
  simpa using h.bound ds hd

/-- A smooth poly-log tame periodic curve or function. -/
structure Loop (L : 𝓡) (f : 𝓡 → F) : Prop where
  reg : Regular f
  smooth : ∀ s, Smooth f s
  periodic : Periodic f L

theorem Loop.der (h : Loop L f) : Loop L (deriv f) :=
  ⟨regular_deriv h.reg, fun s => jet_deriv (h.smooth s), periodic_deriv h.periodic⟩

end

/-- An edit is allowed if supported (modulo periodicity) in the designated
arc, and ε-small in C¹. -/
structure Edit (L ε : 𝓡) (Y X : 𝓡 → Plane) : Prop where
  val : ∀ s, cmag (X s - Y s) ≺ₐ ε
  der : ∀ s, cmag (deriv X s - deriv Y s) ≺ₐ ε
  away : ∀ s, X =ᶠ[𝓝 s] Y ∨ ∃ k ∈ cInt, s - k * L ∈ Icc 0 ε

theorem Edit.trans (h : Edit L ε Y X) (g : Edit L ε X Z) : Edit L ε Y Z where
  val s := by
    rw [← sub_add_sub_cancel (Z s) (X s)]
    actrop [g.val s, h.val s]
  der s := by
    rw [← sub_add_sub_cancel (deriv Z s) (deriv X s)]
    actrop [g.der s, h.der s]
  away s := by
    rcases g.away s with a | a
    · exact (h.away s).imp_left a.trans
    exact .inr a

/-- Points where the patch germs are required to vanish. -/
def Edge (ε s : 𝓡) : Prop :=
  s = 0 ∨ ε ≤ s

/-- Periodize and apply a patch. -/
theorem edit (hL : 0 < L) (le : ε ≤ L) (hy : Loop L Y) (D : 𝓡 → Plane)
    (hr : Regular D)
    (hj : ∀ s ∈ Icc 0 L, Smooth D s)
    (close : ∀ s ∈ Icc 0 L, cmag (D s) ≺ₐ ε ∧ cmag (deriv D s) ≺ₐ ε)
    (hoff : ∀ s, Edge ε s → D =ᶠ[𝓝 s] fun _ => 0) :
    ∃ X, Loop L X ∧ Edit L ε Y X ∧
      ∀ s ∈ Icc 0 L, X s = Y s + D s ∧ deriv X s = deriv Y s + deriv D s := by
  -- Use floor composition: it preserves regularity given matching
  -- germs at the seam, which here are both zero.
  let f (s : 𝓡) := s / L
  let g (p : 𝓡 × 𝓡) := D (p.1 - p.2 * L)
  have rf : Regular f := by unfold f; simp_rw [div_eq_mul_inv]; fun_prop
  have rg : Regular g := hr.after (by fun_prop)
  have sub (s k : 𝓡) : Tendsto (fun t => t - k * L) (𝓝 s) (𝓝 (s - k * L)) :=
    continuousAt_id.sub continuousAt_const
  have seam (s : 𝓡) : ∀ᶠ t in 𝓝 s, g (t, f s - 1) = g (t, f s) := by
    have l := sub s (f s)
    have r := sub s (f s - 1)
    have eq : f s * L = s := div_mul_cancel₀ s hL.ne'
    -- shift the limit points only
    rw [show s - f s * L = 0 by rw [eq, sub_self]] at l
    rw [show s - (f s - 1) * L = L by rw [sub_mul, eq, sub_sub_cancel, one_mul]] at r
    filter_upwards [l.eventually (hoff 0 (.inl rfl)),
      r.eventually (hoff L (.inr le))] with t lt rt
    exact rt.trans lt.symm
  let w (s : 𝓡) := s - cfloor (f s) * L
  let d := D ∘ w
  have hw (s : 𝓡) : w s ∈ Icc 0 L := by
    have le := (le_div_iff₀ hL).mp (cfloor_le (f s))
    have lt := (div_lt_iff₀ hL).mp (lt_cfloor_add_one (f s))
    exact ⟨sub_nonneg.mpr le, sub_le_iff_le_add.mpr (by rw [add_comm, ← add_one_mul]; exact lt.le)⟩
  have pd : Periodic d L := by
    intro s
    suffices w (s + L) = w s from congrArg D this
    unfold w
    rw [show f (s + L) = f s + 1 by unfold f; rw [add_div, div_self hL.ne']]
    have e : cfloor (f s + 1) = cfloor (f s) + 1 :=
      cfloor_eq_of_Ico (cInt.add_mem (cfloor_mem _) cInt.one_mem)
        ⟨by gcongr; apply cfloor_le, by gcongr; apply lt_cfloor_add_one⟩
    rw [e, add_one_mul, add_sub_add_right_eq_sub]
  have rd : Regular d := rf.floor_comp rg isOpen_univ isOpen_univ (subset_univ _) fun s _ _ => seam s
  have germ (s) : d =ᶠ[𝓝 s] fun t => D (t - cfloor (f s) * L) :=
    eventually_floor_comp (g := g) (diff rf s).continuousAt fun _ => seam s
  have eq_arc (s) (hs : s ∈ Icc 0 L) : d =ᶠ[𝓝 s] D := by
    apply (germ s).trans
    rcases lt_or_eq_of_le hs.2 with hs' | rfl
    · rw [cfloor_eq_of_Ico cInt.zero_mem
        ⟨div_nonneg hs.1 hL.le, by rw [zero_add]; exact (div_lt_one hL).mpr hs'⟩,
        zero_mul]
      simp_rw [sub_zero]
      exact .rfl
    · have fs : f s = 1 := div_self hL.ne'
      have hseam := seam s
      rw [fs, sub_self] at hseam
      rw [fs, cfloor_eq_self cInt.one_mem]
      filter_upwards [hseam] with t ht
      simpa only [g, zero_mul, sub_zero] using ht.symm
  have der s : deriv (fun t => Y t + d t) s = deriv Y s + deriv d s :=
    deriv_fun_add (diff hy.reg s) (diff rd s)
  refine ⟨_, ⟨hy.reg.add rd, fun s => (hy.smooth s).add ?_, hy.periodic.add pd⟩,
    ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s hs => ?_⟩
  · exact (jet_shift _ (hj _ (hw s))).congr (germ s)
  · rw [add_sub_cancel_left]
    exact (close _ (hw s)).1
  · rw [der, add_sub_cancel_left, (germ s).deriv_eq, deriv_comp_sub_const]
    exact (close _ (hw s)).2
  · rcases le_total (w s) ε with e | e
    · exact .inr ⟨_, cfloor_mem _, (hw s).1, e⟩
    · left
      filter_upwards [germ s, (sub s _).eventually (hoff _ (.inr e))] with t ht off
      rw [ht, off, add_zero]
  · rw [der, (eq_arc s hs).eq_of_nhds, (eq_arc s hs).deriv_eq]
    exact ⟨rfl, rfl⟩

/-! ## Sites -/

/-- Sites on the allowed arc, with room for disjoint windows of radius `r`. -/
structure Sites (m : ℕ) (L ε : 𝓡) where
  Lpos : 0 < L
  Lbig : 1 ≼ₚ L
  Lsmall : L ≼ₚ 1
  epos : 0 < ε
  ebig : 1 ≼ₚ ε
  esmall : ε ≼ₐ 1
  end_le : ε ≤ L
  c : Fin m → 𝓡
  r : 𝓡
  pos : 0 < r
  big : 1 ≼ₚ r
  mem : ∀ i, c i ∈ Icc 0 L
  left : ∀ i, r ≺ₐ c i
  gap : ∀ {i j}, i ≠ j → r ≺ₐ c i - c j
  short : ∀ i j, c i - c j ≺ₐ L
  edge : ∀ {s}, Edge ε s → ∀ i, r ≺ₐ s - c i

private theorem nat_sub_big {i j : ℕ} (h : i ≠ j) : 1 ≼ₐ (i : 𝓡) - j := by
  have e : 1 ≤ |(i : 𝓡) - j| := le_of_not_gt fun hs =>
    h (Nat.cast_injective (cInt_eq (natCast_mem _ _) (natCast_mem _ _) hs))
  ctrop [e]

theorem sites (hL : 0 < L) (hl : 1 ≼ₚ L) (hL' : L ≼ₚ 1) (hs : ε ≤ L)
    (he : 0 < ε) (hε : 1 ≼ₚ ε) (he' : ε ≼ₐ 1) (m : ℕ) : Nonempty (Sites m L ε) := by
  let d := ε / clogN
  let c (i : Fin m) := d * (i.val + 1)
  refine ⟨⟨hL, hl, hL', he, hε, he', hs, c, d / clogN,
    by ctrop [he], by ctrop [hε],
    fun i => ⟨by ctrop [he], by ctrop [he, hs]⟩,
    fun _ => by ctrop [he],
    fun {i j} h => ?_, fun _ _ => by ctrop [he, hs], fun {s} h i => ?_⟩⟩
  · unfold c
    rw [← mul_sub, add_sub_add_right_eq_sub]
    ctrop [he, nat_sub_big (Fin.val_ne_of_ne h)]
  · rcases h with rfl | h
    · rw [zero_sub]; ctrop [he]
    · ctrop [h, he]

/-! ## Bumps -/

/-- A bump with plateau at `c`, on the scale `d`, and of mass `d`. -/
def bump (c d s : 𝓡) : 𝓡 :=
  cstep (1 + d⁻¹ * (s - c)) - cstep (d⁻¹ * (s - c))

theorem regular_bump (c d : 𝓡) : Regular (bump c d) := by
  unfold bump
  fun_prop

theorem bump_nonneg (c d s : 𝓡) : 0 ≤ bump c d s :=
  sub_nonneg.mpr (monotone_cstep (le_add_of_nonneg_left zero_le_one))

section
variable {c d s : 𝓡}

private theorem bump_center : bump c d =ᶠ[𝓝 c] fun _ => 1 := by
  have h : ContinuousAt (fun t => d⁻¹ * (t - c)) c := by fun_prop
  filter_upwards [h.eventually (flat_cstep_left (by simp)),
    (h.const_add 1).eventually (flat_cstep_right (by simp))] with t l r
  rw [bump, r, l, sub_zero]

theorem bump_off (hd : 0 < d) (hs : d ≺ₐ s - c) :
    bump c d =ᶠ[𝓝 s] fun _ => 0 := by
  have h : 1 < |d⁻¹ * (s - c)| := by ctrop [hd, hs]
  have hc : ContinuousAt (fun t => |d⁻¹ * (t - c)|) s := by fun_prop
  filter_upwards [hc (Ici_mem_nhds h)] with t ht
  refine le_antisymm (sub_nonpos.mpr ?_) (bump_nonneg ..)
  rcases le_abs.mp ht with e | e
  · rw [cstep_one_of_one_le e]
    exact cstep_le_one _
  · rw [cstep_zero_of_nonpos (le_neg_iff_add_nonpos_right.mp e)]
    exact cstep_nonneg _

theorem bump_mass (hd : 0 < d) (hc : c ∈ Icc 0 L) (hl : d ≺ₐ c) (hr : d ≺ₐ L - c) :
    intervalIntegral 0 L (bump c d) = d := by
  -- The bump is the difference of two translates. Only endpoints remain.
  let f := cramp c d
  have n : NearlyInternal f := (cramp.reg _ _).ni
  have nf {a b} : NearlyInternalOn f (uIcc a b) := n.onSet
  have left : intervalIntegral 0 d f = 0 := intervalIntegral_eq_zero_of_uIcc fun s hs =>
    cramp.left hd (((uIcc_of_le hd.le).subset hs).2.trans (by ctrop [hc.1, hl]))
  have right : intervalIntegral L (d + L) f = d := by
    have e : EqOn f (fun _ => 1) (uIcc L (d + L)) := by
      rw [uIcc_of_le (le_add_of_nonneg_left hd.le)]; intro s hs
      exact cramp.right hd ((add_le_of_le_sub_left (by ctrop [sub_nonneg.mpr hc.2, hr])).trans hs.1)
    rw [intervalIntegral_congr e, intervalIntegral_const, smul_eq_mul, mul_one, add_sub_cancel_right]
  have e : bump c d = fun s => f (d + s) - f s := by
    funext s
    unfold bump f
    rw [cramp, cramp, add_sub_assoc, add_div, div_self hd.ne', inv_mul_eq_div]
  rw [e, intervalIntegral_sub (n.after ((NearlyInternalOn.const _).add NearlyInternalOn.id)) nf,
    intervalIntegral_comp_add_left nf, add_zero,
    ← intervalIntegral_add_adjacent (a := 0) (b := d) nf nf, left, zero_add,
    ← intervalIntegral_add_adjacent (b := L) nf nf, right, add_sub_cancel_left]

theorem jet_bump (c d s : 𝓡) : VJet .poly {d} (bump c d) s 1 := by
  have hi : VJetOffset .poly {d} (fun t => t) s d := by
    apply VJetOffset.id
    apply singleton_subset_iff.mpr
    change cmag d ≼ₚ d
    actrop
  have ha : VJetOffset .poly {d} (fun t => d⁻¹ * (t - c)) s 1 :=
    ((hi.sub (.const c)).const_smul (d⁻¹)).mono (by ctrop)
  exact (VJetOffset.add (.const 1) ha).cstep.sub ha.cstep

private theorem smooth_bump (hd : 1 ≼ₚ d) (c s : 𝓡) : Smooth (bump c d) s := by
  refine (jet_bump c d s).extend_span ?_
  rintro _ rfl
  have h : d ≠ 0 := by ctrop (mode := polylog) [hd]
  exact (show d⁻¹ • d = 1 by rw [smul_eq_mul, inv_mul_cancel₀ h]) ▸
    VSpan.smul (by ctrop [hd]) (mem_singleton d)

end

/-! ## Moving the samples -/

/-- Mixed Hessian data. No need to normalize directions, so this is
polynomial. It will give the response to displacements along the normal. -/
def samples (p v : Fin m → Plane) : Matrix (Fin m) (Fin m) 𝓡 :=
  .of fun i j => hess (i.val + 1) (p j) (v j) (perp (v j))

private def axis (i : Fin m) : Plane := (0, i.val)

private theorem prod_big {ι : Type} {s : Finset ι} {f : ι → 𝓡}
    (h : ∀ i ∈ s, 1 ≼ₐ f i) : 1 ≼ₐ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≼ₐ ·) (fun _ _ a b => by ctrop [a, b]) (by ctrop) h

private theorem axis_big :
    1 ≼ₚ (samples (m := m) axis (fun _ => (1, 1))).det := by
  have he : samples (m := m) axis (fun _ => (1, 1)) =
      Matrix.diagonal (fun i => 3 * ((i.val : 𝓡) + 1) / 2) *
        (Matrix.vandermonde (fun i => (i.val : 𝓡))).transpose := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hess_axis _ _
  rw [he, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]
  have hd : 1 ≼ₐ ∏ i : Fin m, 3 * ((i.val : 𝓡) + 1) / 2 :=
    prod_big fun i _ => by ctrop
  have hv : 1 ≼ₐ ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((j.val : 𝓡) - i.val) :=
    prod_big fun _ _ => prod_big fun _ hj =>
      nat_sub_big (Fin.val_fin_lt.mpr (Finset.mem_Ioi.mp hj)).ne'
  ctrop [hd, hv]

open Polynomial

private theorem det_poly (p q v w : Fin m → Plane) :
    ∃ P : 𝓡[X], ∀ t : 𝓡, P.eval t = (samples (p + t • q) (v + t • w)).det := by
  let lift (f g : Fin m → Plane) (j : Fin m) :=
    (Polynomial.C (f j).1 + Polynomial.X * Polynomial.C (g j).1,
     Polynomial.C (f j).2 + Polynomial.X * Polynomial.C (g j).2)
  let M : Matrix (Fin m) (Fin m) 𝓡[X] := .of fun i j =>
    hess (i.val + 1) (lift p q j) (lift v w j) (-(lift v w j).2, (lift v w j).1)
  refine ⟨M.det, fun t => ?_⟩
  change aeval t M.det = _
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change aeval t (hess _ _ _ _) = hess _ _ _ _
  rw [← hess_map]
  simp only [lift, map_add, map_mul, map_neg, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  rfl

/-- If a polynomial is non-small at one, it is non-small even on samples near zero. -/
private theorem extrapolate (P : 𝓡[X]) (hP : 1 ≼ₚ P.eval 1)
    {d : 𝓡} (hd : 1 ≼ₚ d) (hd' : d ≼ₚ 1) :
    ∃ n : ℕ, 1 ≼ₚ P.eval (d * n) := by
  by_contra! h
  let s := Finset.range (P.natDegree + 1)
  have hn : d ≠ 0 := by ctrop (mode := polylog) [hd]
  let v (n : ℕ) : 𝓡 := d * n
  have hv : InjOn v (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.cast_injective (mul_left_cancel₀ hn e)
  have he : P.degree < s.card := by
    apply degree_le_natDegree.trans_lt
    dsimp [s]
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_self P.natDegree
  apply show ¬ P.eval 1 ≺ₚ 1 from fun hx => hx hP
  conv_lhs => arg 2; rw [Lagrange.eq_interpolate hv he]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_induction _ (· ≺ₚ 1) (fun _ _ a b => by ctrop [a, b])
    (by ctrop) (fun i _ => ?_)
  have hi : (Lagrange.basis s v i).eval 1 ≼ₚ 1 := by
    rw [Lagrange.basis, eval_prod]
    refine Finset.prod_induction _ (· ≼ₚ 1) (fun _ _ a b => by ctrop [a, b])
      (by ctrop) (fun j hj => ?_)
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
    dsimp [v]
    rw [← mul_sub]
    ctrop [hd, hd', nat_sub_big (Finset.ne_of_mem_erase hj).symm]
  rw [eval_mul, eval_C]
  ctrop [hi, h i]

def sampleMatrix (p : Sites m L ε) (X : 𝓡 → Plane) :=
  samples (X ∘ p.c) (deriv X ∘ p.c)

theorem smooth_line {x v : Plane} (hx : cmag x ≼ₚ 1) (hv : cmag v ≼ₚ 1)
    {c s : 𝓡} (hc : c ≼ₚ 1) (hs : s ≼ₚ 1) :
    Smooth (fun t => x + (t - c) • v) s := by
  have j : Smooth (fun t => t) s := VJet.id (by actrop [hs]) (singleton_subset_iff.mpr
    (show cmag (1 : 𝓡) ≼ₚ 1 by actrop))
  exact (VJet.const hx).add
    (((j.sub (.const (by actrop [hc]))).smul (.const hv)).mono (by ctrop))

private theorem template (p : Sites m L ε) (hy : Loop L Y) :
    ∃ D : 𝓡 → Plane, Regular D ∧
      (∀ s ∈ Icc 0 L, Smooth D s) ∧
      (∀ s, Edge ε s → D =ᶠ[𝓝 s] fun _ => 0) ∧
      Y ∘ p.c + D ∘ p.c = axis ∧
      deriv Y ∘ p.c + deriv D ∘ p.c = fun _ => (1, 1) := by
  -- D is the direction to a test configuration on the vertical axis.
  let v : Plane := (1, 1)
  let f i s := axis i + (s - p.c i) • v
  let D s := ∑ i, bump (p.c i) p.r s • (f i s - Y s)
  have reg : Regular D := RegularOn.sum fun i _ =>
    (regular_bump _ _).smul ((show Regular (f i) by unfold f; fun_prop).sub hy.reg)
  have germ i : (fun s => Y s + D s) =ᶠ[𝓝 (p.c i)] f i := by
    have off : ∀ᶠ s in 𝓝 (p.c i), ∀ j, i ≠ j → bump (p.c j) p.r s = 0 := by
      refine eventually_all.mpr fun j => ?_
      rw [eventually_all]
      exact fun h => bump_off p.pos (p.gap h)
    filter_upwards [off, bump_center (d := p.r)] with s hs plateau
    dsimp only [D]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
      rw [hs _ hj.symm, zero_smul]), plateau, one_smul, add_sub_cancel]
  refine ⟨D, reg, fun s hs => ?_, fun s hs => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · refine VJet.sum (fun i _ => ?_)
    have j : Smooth (f i) s := smooth_line (by unfold axis; actrop) (by actrop)
      (by ctrop [(p.mem i).1, (p.mem i).2, p.Lsmall]) (by ctrop [hs.1, hs.2, p.Lsmall])
    simpa only [mul_one] using (smooth_bump p.big (p.c i) s).smul (j.sub (hy.smooth s))
  · have off := eventually_all.mpr fun i => bump_off p.pos (p.edge hs i)
    filter_upwards [off] with t ht
    exact Finset.sum_eq_zero (fun i _ => by rw [ht, zero_smul])
  · exact (germ i).eq_of_nhds.trans (by unfold f; rw [sub_self, zero_smul, add_zero])
  · refine (deriv_fun_add (diff hy.reg _) (diff reg _)).symm.trans ((germ i).deriv_eq.trans ?_)
    unfold f
    rw [deriv_const_add, deriv_smul_const (by fun_prop), deriv_sub_const, deriv_id'', one_smul]

/-- Allowed edit giving independent sample data. -/
theorem sample_edit (p : Sites m L ε) (hy : Loop L Y) :
    ∃ X, Loop L X ∧ Edit L ε Y X ∧ 1 ≼ₚ (sampleMatrix p X).det := by
  obtain ⟨D, hr, hj, hoff, pos, vel⟩ := template p hy
  obtain ⟨P, hP⟩ := det_poly (Y ∘ p.c) (D ∘ p.c) (deriv Y ∘ p.c) (deriv D ∘ p.c)
  have one : 1 ≼ₚ P.eval 1 := by
    rw [hP, one_smul, one_smul, pos, vel]
    exact axis_big
  -- Find a poly-log scale of displacement small enough to be allowed.
  let size s := cmag (D s, deriv D s)
  have ni : NearlyInternal size := ni_cmag.after (hr.prod (regular_deriv hr)).ni
  obtain ⟨t, ht, mx⟩ := kSet_Icc.exists_isMaxOn (nonempty_Icc.mpr p.Lpos.le)
    ni.onSet
  let B := max 1 (size t)
  have up : B ≼ₚ 1 := by actrop [(hj t ht).eval, (jet_deriv (hj t ht)).eval]
  let r := ε / B / clogN
  have small : r ≼ₚ 1 := by actrop [p.esmall]
  have big : 1 ≼ₚ r := by actrop [up, p.ebig]
  -- Polynomial extrapolation at this scale.
  obtain ⟨n, hn⟩ := extrapolate P one big small
  let a : 𝓡 := r * n
  let F s := a • D s
  have der s : deriv F s = a • deriv D s :=
    ((diff hr s).hasDerivAt.const_smul a).deriv
  have smooth s (hs : s ∈ Icc 0 L) : Smooth F s :=
    ((VJet.const (show cmag a ≼ₚ 1 by actrop [small])).smul (hj s hs)).mono (by ctrop)
  have close s (hs : s ∈ Icc 0 L) : cmag (F s) ≺ₐ ε ∧ cmag (deriv F s) ≺ₐ ε := by
    rw [der]
    have hs' : cmag (D s, deriv D s) ≤ B := (mx hs).trans (le_max_right ..)
    rw [cmag_prod] at hs'
    constructor <;> actrop [hs', p.epos]
  have off s (hs : Edge ε s) : F =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hoff s hs] with t ht
    unfold F
    rw [ht, smul_zero]
  obtain ⟨X, hx, he, eq⟩ := edit p.Lpos p.end_le hy F ((RegularOn.const a).smul hr) smooth close off
  have pos : X ∘ p.c = Y ∘ p.c + a • (D ∘ p.c) := funext fun i => (eq _ (p.mem i)).1
  have vel : deriv X ∘ p.c = deriv Y ∘ p.c + a • (deriv D ∘ p.c) :=
    funext fun i => (eq _ (p.mem i)).2.trans (congrArg _ (der _))
  refine ⟨X, hx, he, ?_⟩
  rw [sampleMatrix, pos, vel, ← hP]
  exact hn

end RippleAux
end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
