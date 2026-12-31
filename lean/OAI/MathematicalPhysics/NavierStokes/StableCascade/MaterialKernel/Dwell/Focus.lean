module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Definition
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Dwell.KernelAtFocalScale
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Dwell.Symbol
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.ElemReg

/-!
# The rank-one focal profile

On a dwell and inside the unit ball in zoom coordinates, the zoomed
kernel has as leading term a fixed rank-one matrix times a scalar
profile of one linear coordinate. We prove this quantitatively in
jets. Thus the response of all the conormal atoms is described by
simple symbols, times derivatives of this profile. We begin with its
scalar calculation: at two rational samples the adjacent derivative
pairs are independent with unit determinant.

The end of this file concludes the proof that the focusing
hypothesis implies separation.
-/

open OAI.Analysis NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.MaterialKernel.Dwell
open AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastCol Fast

open Set

namespace Profile

def side : Bool → ℚ
  | false => 3 / 4
  | true => -3 / 4

/-- Evaluate the `j`th derivative of `u^i * inverse(u)^n` at the sample. -/
private def table (t : Bool) : ℕ → ℕ → ℕ → ℚ
  | 0 => fun i n => (side t) ^ i * (4 / 5) ^ n
  | j + 1 => fun i n =>
    i * table t j (i - 1) n - n * table t j (i + 1) (n + 2)

private def val (t : Bool) (j : ℕ) :=
  3 * table t j 0 5 - table t j 0 3

private theorem check_nonzero : ∀ t (j : Fin 5), val t j ≠ 0 := by decide +kernel

private theorem check_det : ∀ j : Fin 4,
    val false j * val true (j.val + 1) - val true j * val false (j.val + 1) ≠ 0 := by
  decide +kernel

variable [Scale]

def sample (t : Bool) : 𝓡 := side t

def inverse (u : 𝓡) : 𝓡 := (csqrt (1 + u ^ 2))⁻¹

def f (u : 𝓡) : 𝓡 := 3 * inverse u ^ 5 - inverse u ^ 3

def values (t : Bool) (j : ℕ) : 𝓡 :=
  cds univ (List.replicate j (1 : 𝓡)) f (sample t)

theorem reg_inverse (u) : RegularAt inverse u := by
  have h : (0 : 𝓡) < 1 + u ^ 2 := by positivity
  unfold inverse
  exact (((RegularAt.const _).add (RegularAt.id.pow _)).csqrt h).inv (csqrt_pos.mpr h).ne'

theorem reg_f (u) : RegularAt f u := by
  have h := reg_inverse u
  exact ((RegularAt.const _).mul (h.pow _)).sub (h.pow _)

theorem inverse_sample (t) : inverse (sample t) = 4 / 5 := by
  have e : 1 + (sample t) ^ 2 = (5 / 4) ^ 2 := by
    cases t <;> norm_num [sample, side]
  rw [inverse, e, csqrt_sq_eq_abs, abs_of_pos (show (0 : 𝓡) < 5 / 4 by norm_num)]
  norm_num

private theorem dirDerivWithin_inverse (u) :
    dirDerivWithin univ 1 inverse u = - (u * inverse u ^ 3) := by
  have h : (0 : 𝓡) < 1 + u ^ 2 := by positivity
  have hne := (csqrt_pos.mpr h).ne'
  have h₁ : HasDerivAt (fun u => 1 + u ^ 2) (2 * u) u := by
    have hj := hasDerivAt_id' u
    simpa only [sq, two_mul, one_mul, mul_one] using! (hj.fun_mul hj).const_add 1
  have h₂ := HasDerivAt.comp u (h := fun u => 1 + u ^ 2) (hasDerivAt_csqrt h) h₁
  have hr := (h₂.fun_inv hne).deriv
  rw [dirDerivWithin_one, derivWithin_univ]
  refine hr.trans ?_
  simp only [Function.comp_apply, inverse]
  field_simp

private def g (i n : ℕ) (u : 𝓡) := u ^ i * inverse u ^ n

private theorem reg_g (i n u) : RegularAt (g i n) u :=
  (RegularAt.id.pow _).mul ((reg_inverse _).pow _)

private theorem dirDerivWithin_g (i n : ℕ) :
    dirDerivWithin univ 1 (g i n) =
      (fun u => i * g (i - 1) n u - n * g (i + 1) (n + 2) u) := by
  funext u
  have h := reg_inverse u
  unfold g
  rw [(RegularAt.id.pow i).cdr.dirDerivWithin_mul (h.pow n).cdr, RegularAt.id.cdr.dirDerivWithin_pow,
    dirDerivWithin_id_univ, h.cdr.dirDerivWithin_pow, dirDerivWithin_inverse]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ _ i, pow_add]
    ring

private theorem table_ok (t : Bool) (j i n : ℕ) :
    cds univ (List.replicate j 1) (g i n) (sample t) = table t j i n := by
  induction j generalizing i n with
  | zero =>
    change (sample t) ^ i * inverse (sample t) ^ n = _
    rw [inverse_sample, table, sample]
    push_cast
    rfl
  | succ j ih =>
    have a := reg_g (i - 1) n (sample t)
    have b := reg_g (i + 1) (n + 2) (sample t)
    rw [List.replicate_add, cds_append]
    change cds univ _ (dirDerivWithin univ 1 (g i n)) _ = _
    rw [dirDerivWithin_g, ((RegularAt.const _).mul a).cdr.cds_sub ((RegularAt.const _).mul b).cdr,
      a.cdr.cds_const_mul, b.cdr.cds_const_mul, ih, ih, table]
    push_cast
    rfl

private theorem values_eq (t j) : values t j = val t j := by
  have h := reg_g 0 5 (sample t)
  rw [values, show f = (fun u => 3 * g 0 5 u - g 0 3 u) from by funext; simp [g, f],
    ((RegularAt.const _).mul h).cdr.cds_sub (reg_g 0 3 _).cdr, h.cdr.cds_const_mul,
    table_ok, table_ok, val]
  push_cast
  rfl

theorem norm_sample (t) : ‖sample t‖ = 1 := norm_ratCast_col (by cases t <;> norm_num [side])

theorem isPair : IsPair values where
  unit t j hj := by
    rw [values_eq]
    exact norm_ratCast_col (check_nonzero t ⟨j, by omega⟩)
  det j hj := by
    rw [values_eq, values_eq, values_eq, values_eq, ← Rat.cast_mul,
      ← Rat.cast_mul, ← Rat.cast_sub]
    exact norm_ratCast_col (check_det ⟨j, by omega⟩)

end Profile

namespace Shot

open Filter

variable [Scale] {s : Shot} {z : AsymptoticVector3}

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Congruence of unit jets modulo η, at a zoom point z. -/
structure Match (s : Shot) (z : AsymptoticVector3) (f g : AsymptoticVector3 → E) : Prop where
  rhs : JetBound (dirs 1) g z 1
  diff : JetBound (dirs 1) (fun u => f u - g u) z ‖s.S.η‖

namespace Match

variable {f g : AsymptoticVector3 → E}

theorem const {a b : E} (hd : ‖a - b‖ ≤ ‖s.S.η‖) (hb : ‖b‖ ≤ 1) :
    Match s z (fun _ => a) (fun _ => b) :=
  ⟨.const_of hb, .const_of hd⟩

theorem same {a : E} (ha : ‖a‖ ≤ 1) : Match s z (fun _ => a) (fun _ => a) :=
  const (by simp) ha

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

theorem prod {f' g' : AsymptoticVector3 → F} (h : Match s z f g) (h' : Match s z f' g') :
    Match s z (fun u => (f u, f' u)) (fun u => (g u, g' u)) :=
  ⟨h.rhs.prod_same h'.rhs, h.diff.prod_same h'.diff⟩

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

theorem lhs (h : Match s z f g) : JetBound (dirs 1) f z 1 := by
  simpa only [sub_add_cancel] using (h.diff.mono s.S.small.le).add_same h.rhs

theorem smul {a b : AsymptoticVector3 → 𝓡} (ha : Match s z a b) (h : Match s z f g) :
    Match s z (fun u => a u • f u) (fun u => b u • g u) :=
  ⟨ha.rhs.smul_one_left h.rhs,
    ((ha.lhs.smul_one_left h.diff).add_same (ha.diff.smul_one_right h.rhs)).congr
      (Eventually.of_forall (by intro; dsimp; rw [smul_sub, sub_smul, sub_add_sub_cancel]))⟩

/-- Congruence persists through substitution. Interpolate between
the arguments along the straight segment. On that segment even
the interpolation variable has controlled derivatives with radius
`‖η‖⁻¹`; hence the endpoint difference has the desired factor.
We first argue with independent variables (y,v): base point and
displacement; this avoids needing a joint `RegularOn` domain for f,g. -/
theorem comp (h : Match s z f g)
    {k : E → F} {D : Set E} (hr : RegularOn k D) (ho : IsOpen D)
    (hk : ∀ y, ‖y - g z‖ ≤ ‖s.S.η‖ →
      y ∈ D ∧ JetBound {v | ‖v‖ ≤ 1} k y 1) :
    Match s z (fun u => k (f u)) (fun u => k (g u)) := by
  refine ⟨(hk _ (by simp)).2.comp_ball h.rhs, ?_⟩
  let mix (p : 𝓡 × E × E) := p.2.1 + p.1 • p.2.2
  have op : IsOpen (mix ⁻¹' D) := ho.preimage (by unfold mix; fun_prop)
  have reg : RegularOn (fun p => k (mix p)) (mix ⁻¹' D) :=
    hr.comp (.add RegularOn.id.snd.fst (.smul RegularOn.id.fst RegularOn.id.snd.snd)) fun _ hp => hp
  let x := (g z, f z - g z)
  let Q := {v : E | ‖v‖ ≤ 1} ×ˢ {v : E | ‖v‖ ≤ ‖s.S.η‖}
  have time {t : 𝓡} (ht : t ∈ Icc 0 1) : ‖t‖ ≤ 1 :=
    (AsymptoticField.norm_mono ht.1 ht.2).trans norm_one.le
  have near t (ht : t ∈ Icc 0 1) : ‖mix (t, x) - g z‖ ≤ ‖s.S.η‖ := by
    simp only [mix, x, add_sub_cancel_left]
    exact um_smul_left (time ht) h.diff.norm
  have aux : JetBound Q (fun p => k (mix (1, p)) - k (mix (0, p))) x (1 / ‖s.S.η⁻¹‖) := by
    refine reg.sub_slice_jetNorm (by simp [Q]) op (fun t ht => (hk _ (near t ht)).1) ?_
      (inv_ne_zero s.S.η_ne) (norm_inv _).le
    intro t ht
    refine (hk _ (near t ht)).2.comp_ball ?_
    have a := (JetBound.id_box h.rhs.norm).comp_fst (R := Q) (p := x) fun _ hp => hp.1
    have b := (JetBound.id_box h.diff.norm).comp_snd (R := Q) (p := x) fun _ hp => hp.2
    have ht' := (time ht).trans ((one_lt_inv₀ s.S.ηpos).mpr s.S.small).le
    refine (a.comp_snd (fun _ hp => hp.2)).add_same ?_
    refine JetBound.mono ?_ (inv_mul_cancel₀ s.S.ηpos.ne').le
    let R := {v : 𝓡 | ‖v‖ ≤ ‖s.S.η‖⁻¹} ×ˢ Q
    exact JetBound.smul ((JetBound.id_box ht').comp_fst (R := R) (p := (t, x)) (fun _ hp => hp.1))
      (b.comp_snd (R := R) (p := (t, x)) fun _ hp => hp.2)
  simpa [mix] using aux.comp (f := fun u => (g u, f u - g u)) (h.rhs.map.prod h.diff.map)

end Match
end

variable {j : ℕ}

namespace Match
variable {f g : AsymptoticVector3 → AsymptoticMatrix3}

theorem partials (h : Match s z f g) (l : Multi j) :
    Match s z (md l f) (md l g) := by
  have a := jet_md h.rhs zero_lt_one l
  have b := jet_md h.diff zero_lt_one l
  rw [inv_one, one_pow, one_mul] at a b
  refine ⟨a, b.congr ?_⟩
  filter_upwards [h.lhs.reg.eventually, h.rhs.reg.eventually] with u hf hg
  exact (md_sub hf hg l).symm

theorem directional (h : Match s z f g)
    {a b : AsymptoticVector3 → AsymptoticVector3} (ha : Match s z a b) :
    Match s z (fun u => dirDerivWithin univ (a u) f u) (fun u => dirDerivWithin univ (b u) g u) := by
  have m := jet_direction h.rhs zero_lt_one ha.rhs
  have d := jet_direction h.diff zero_lt_one ha.lhs
  have e := jet_direction h.rhs zero_lt_one ha.diff
  simp only [div_one, mul_one, one_mul] at m d e
  refine ⟨m, (d.add_same e).congr ?_⟩
  filter_upwards [h.lhs.reg.eventually, h.rhs.reg.eventually] with u hf hg
  rw [hf.cdr.dirDerivWithin_sub hg.cdr]
  simp only [dirDerivWithin, map_sub, sub_add_sub_cancel]

theorem through_form {v v' y y' : AsymptoticVector3 → AsymptoticVector3}
    (hv : Match s z v v') (hy : Match s z y y') (h : Match s z f g)
    (hn : ‖v' z‖ = 1) :
    Match s z (fun u => form (v u) (y u) (f u)) (fun u => form (v' u) (y' u) (g u)) := by
  let D := {p : AsymptoticVector3 × AsymptoticVector3 × AsymptoticMatrix3 | p.1 ≠ 0}
  have hr : RegularOn (fun p => form p.1 p.2.1 p.2.2) D := by
    have b := RegularOn.id (S := D)
    have a := (b.fst.clen fun _ hp => hp).inv fun p hp =>
      norm_pos_iff.mp ((norm_clen p.1).trans_gt (norm_pos_iff.mpr hp))
    exact (((RegularOn.const _).mul (a.pow 5)).smul
      (b.snd.fst.vecMulVec b.snd.fst)).sub
        ((a.pow 3).smul (b.snd.snd.matMul b.snd.snd.transpose))
  have trio := hv.prod (hy.prod h)
  refine trio.comp hr (isOpen_ne_fun continuous_fst continuous_const) ?_
  intro p hp
  have hp' : ‖p‖ ≤ 1 := s.unit_of_close hp trio.rhs.norm
  have ha : ‖p.1‖ = 1 := by
    rw [Prod.norm_def] at hp
    exact (um_eq_of_near (((max_le_iff.mp hp).1.trans_lt s.S.small).trans_eq hn.symm)).trans hn
  have b := JetBound.id_box hp'
  refine ⟨norm_pos_iff.mp (ha.trans_gt zero_lt_one), ?_⟩
  simpa using jet_form b.fst b.snd.fst b.snd.snd ha zero_lt_one

end Match

/-! ## Principal profile -/

variable (s)

def V (u) := asymptoticUnitVec 0 + s.longModel *ᵥ u

def M (u) := Profile.f (s.P.ξ ⬝ᵥ u) • s.P.XX

theorem K_scaled :
    s.K = fun u => form (s.short + s.long *ᵥ u) (s.Y u) (s.S.ε • s.A⁻¹) := by
  funext u
  rw [K_eq, ← s.expand, form, form, clen_smul, abs_of_pos (inv_pos.mpr s.S.εpos),
    mul_inv, inv_inv, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  simp only [← mul_smul]
  congr 2 <;> ring

theorem model_eq : s.M = fun u => form (s.V u) s.P.X s.invModel := by
  have hd : (asymptoticUnitVec 0 : AsymptoticVector3) ⬝ᵥ asymptoticUnitVec 0 =
    1 := by simp [asymptoticUnitVec]
  funext u
  have hl : clen (s.V u) = csqrt (1 + (s.P.ξ ⬝ᵥ u) ^ 2) := by
    rw [clen, V, s.longModel_mulVec, add_dotProduct, dotProduct_add, dotProduct_add]
    simp [dotProduct_smul, asymptoticUnitVec, sq]
  rw [form, hl, invModel, Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec, hd, one_smul, ← sub_smul]
  rfl

theorem sq_le : ‖s.S.ε ^ 2‖ ≤ ‖s.S.η‖ := by
  rw [norm_pow, sq]
  exact (mul_le_of_le_one_right (norm_nonneg _) s.S.ε_le).trans s.S.ε_le_η

theorem match_Y (hz : ‖z‖ ≤ 1) : Match s z s.Y (fun _ => s.P.X) := by
  refine ⟨.const_of s.P.norm_X.le, ?_⟩
  unfold Y Setup.angle
  simp_rw [add_sub_right_comm _ _ s.P.X]
  exact (JetBound.const_of (s.S.axis_close s.P)).add_same
    ((JetBound.const_of s.sq_le).smul_one_right (JetBound.id_box hz))

theorem Lit.match_K {s} (h : Lit s) (hz : ‖z‖ ≤ 1) : Match s z s.K s.M := by
  have hv : Match s z (fun u => s.short + s.long *ᵥ u) s.V := by
    constructor
    · exact (JetBound.const_of (norm_asymptoticUnitVec _).le).add_same
        (((JetBound.const_of s.norm_longModel).mulVec (JetBound.id_box hz)).mono (one_mul _).le)
    · simp only [V, add_sub_add_comm, ← Matrix.sub_mulVec]
      exact (JetBound.const_of h.short_close).add_same
        (((JetBound.const_of h.long_close).mulVec (JetBound.id_box hz)).mono (mul_one _).le)
  have hn : ‖s.V z‖ = 1 := by
    refine le_antisymm hv.rhs.norm ?_
    have h0 : s.V z 0 = 1 := by simp [V, s.longModel_mulVec, asymptoticUnitVec]
    simpa [h0] using norm_le_pi_norm (s.V z) 0
  rw [K_scaled, model_eq]
  exact hv.through_form (s.match_Y hz) (.const h.inv_close s.norm_invModel) hn

/-! ## Base derivatives -/

/-- Model the zoomed base derivative by a constant direction on the
principal profile. Only its contraction against the frequency matters. -/
theorem Lit.match_base {s} (h : Lit s) (hz : ‖z‖ ≤ 1) (i) :
    ∃ d, s.P.ξ ⬝ᵥ d = s.P.h * s.P.ξ i ∧
      Match s z (s.Z (.base i)) (dirDerivWithin univ d s.M) := by
  let v := s.D i *ᵥ s.P.X
  let r := s.P.ξ ⬝ᵥ v - s.P.h * s.P.ξ i
  let d := v - r • asymptoticUnitVec 2
  refine ⟨d, ?_, ?_⟩
  · simp [d, dotProduct_sub, dotProduct_smul, s.freq_end, r]
  have hr : ‖r • (asymptoticUnitVec 2 : AsymptoticVector3)‖ ≤ ‖s.S.η‖ := by
    have hb := h.curve _ (norm_asymptoticUnitVec i).le
    rw [show s.P.ξ ⬝ᵥ asymptoticUnitVec i = s.P.ξ i by simp [asymptoticUnitVec]] at hb
    rw [norm_smul, norm_asymptoticUnitVec, mul_one]
    exact hb
  have hd : Match s z (fun u => s.D i *ᵥ s.Y u) (fun _ => d) := by
    have hv : ‖v‖ ≤ 1 := (norm_mulVec_le ..).trans (by rw [s.P.norm_X, mul_one]; exact h.bend i)
    refine ⟨.const_of (um_sub hv (hr.trans s.S.small.le)), ?_⟩
    simp only [d, v, sub_sub_eq_add_sub, add_sub_right_comm _ (r • _), ← Matrix.mulVec_sub]
    exact (((JetBound.const_of (h.bend i)).mulVec (s.match_Y hz).diff).mono (one_mul _).le).add_same
      (.const_of hr)
  have ht := (h.match_K hz).directional hd
  refine ⟨ht.rhs, ?_⟩
  simp only [Z]
  simp_rw [sub_right_comm _ (_ • _) (dirDerivWithin univ d _ _)]
  exact ht.diff.sub_same ((s.jet_correction i (h.match_K hz).lhs (h.bend i)).mono
    (by rw [one_mul, mul_one]; exact s.sq_le))

/-! ## Differentiating the principal profile -/

private theorem cds_scalar_aux (u : 𝓡) (ws vs : List 𝓡) :
    cds univ (ws ++ vs) Profile.f u =
      vs.prod * cds univ (ws ++ List.replicate vs.length 1) Profile.f u := by
  induction vs generalizing ws with
  | nil => simp
  | cons v vs ih =>
    have h := (Profile.reg_f u).cdr.cds_smul_dir ws vs v 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h
    have e := ih (ws ++ [1])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [h, e, List.prod_cons, ← mul_assoc, List.length_cons, List.replicate_succ]

variable (l : Multi j) (b : Bool)

theorem md_model (vs : List AsymptoticVector3) :
    md l (cds univ vs s.M) (Profile.sample b • asymptoticUnitVec 2) =
      l.mono s.P.ξ •
        ((vs.map (s.P.ξ ⬝ᵥ ·)).prod * Profile.values b (j + vs.length)) • s.P.XX := by
  rw [md, ← cds_append]
  let X := Profile.sample b • (asymptoticUnitVec 2 : AsymptoticVector3)
  let L := (dotProductBilin 𝓡 𝓡 s.P.ξ).toContinuousLinearMap
  let R := (ContinuousLinearMap.id 𝓡 𝓡).smulRight s.P.XX
  let ws := l.val.toList.map asymptoticUnitVec ++ vs
  have e : L X = Profile.sample b := by
    change s.P.ξ ⬝ᵥ (_ • asymptoticUnitVec 2) = _
    rw [dotProduct_smul, s.freq_end, smul_eq_mul, mul_one]
  have a := Profile.reg_f (L X)
  refine (((a.comp (RegularAt.id.clm L)).cdr.cds_clm R ws).trans ?_)
  rw [a.cdr.cds_comp_clm L, e, ← mul_smul]
  have h := cds_scalar_aux (Profile.sample b) [] (ws.map L)
  simp only [List.nil_append, List.length_map] at h
  have hn : ws.length = j + vs.length := by simp [ws]
  have he : L ∘ asymptoticUnitVec = s.P.ξ := by
    funext i; change s.P.ξ ⬝ᵥ asymptoticUnitVec i = _; simp [asymptoticUnitVec]
  have hm : (l.val.toList.map s.P.ξ).prod = l.mono s.P.ξ := by
    rw [Multi.mono, ← Multiset.coe_toList l.val]
    simp
  rw [h, hn]
  unfold ws
  rw [List.map_append, List.prod_append, List.map_map, he, hm, mul_assoc]
  rfl

variable {s l b}

/-- Leading atom estimate at the near sample. -/
theorem Lit.near (h : Lit s) (F : Flavor) (l : Multi j) (b) :
    ‖s.integrand F l (Profile.sample b • asymptoticUnitVec 2) -
      l.mono s.P.ξ • (F.factor s.S s.P * Profile.values b (F.order j)) • s.P.XX‖ ≤ ‖s.S.η‖ := by
  have hz : ‖Profile.sample b • (asymptoticUnitVec 2 : AsymptoticVector3)‖ ≤ 1 := by
    rw [norm_smul, Profile.norm_sample, norm_asymptoticUnitVec, one_mul]
  have hk := h.match_K hz
  have meas (a : AsymptoticVector3 → 𝓡) (c : 𝓡)
      (ha : Match s (Profile.sample b • asymptoticUnitVec 2) a (fun _ => c)) :
      ‖a (Profile.sample b • asymptoticUnitVec 2) • md l s.K
        (Profile.sample b • asymptoticUnitVec 2) -
        l.mono s.P.ξ • (c * Profile.values b j) • s.P.XX‖ ≤ ‖s.S.η‖ := by
    have hm := s.md_model l b []
    simp [cds_nil] at hm
    rw [mul_smul, smul_comm _ c, ← hm]
    exact (ha.smul (hk.partials l)).diff.norm
  unfold integrand
  cases F
  case plain => exact meas (fun _ => 1) _ (.same norm_one.le)
  case coord i =>
    exact meas (fun u => s.Y u i) (s.P.X i)
      ⟨(s.match_Y hz).rhs.apply i, (s.match_Y hz).diff.apply i⟩
  case heat i k =>
    simp only [Flavor.post, one_smul]
    unfold Z
    rw [md_smul hk.lhs.reg]
    exact meas (fun _ => s.H i k) (s.S.g s.P.group i k)
      (.const ((s.H - s.S.g s.P.group).norm_entry_le_entrywise_sup_norm.trans h.heat)
        (Matrix.norm_entry_le_entrywise_sup_norm _ |>.trans (s.S.norm_g _)))
  case base i =>
    obtain ⟨d, hd, hm⟩ := h.match_base hz i
    have he := s.md_model l b [d]
    simp [hd] at he
    simp only [Flavor.post, one_smul, Flavor.factor, Flavor.order]
    rw [← he]
    exact (hm.partials l).diff.norm

end Shot

/-! ## Focusing dwells imply separation -/

public theorem separates [Scale] {a : Aperture} {m : Motion}
    (hi : Illuminates a m) (hc : Controls a m) : Separates a m := by
  obtain ⟨S, hs⟩ := hi
  apply AtomTests.separates (S := S)
  refine ⟨Profile.values, Profile.isPair, ?_⟩
  intro n P b
  obtain ⟨τ, hτ⟩ := S.exists_filter P n (Profile.norm_sample b).le
  refine ⟨τ, ?_⟩
  intro x hx F j hj l
  let s t := Shot.mk S P m x t
  apply hτ (k := fun t => (s t).integrand F l) (hs P x hx)
  constructor
  · exact bundle S P hc hx F l
  · intro t ht B hB hb z hz
    exact ((s t).background (hc.det_ne ht hx) hB hb hz hj l).1
  · intro t ht hb ha z hz
    exact ((s t).background (hc.det_ne ht hx) S.B_one hb hz hj l).2 ha
  · intro t _ hf
    have h : (s t).Lit := hf
    exact ⟨h.near F l b, h.far hj l⟩

end StableCascade.MaterialKernel.Dwell

end

end OAI.MathematicalPhysics.NavierStokes
