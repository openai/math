module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic

/-!
# Elementary modular group facts

Fixed points, deck normalizer, and conjugation by translation through 7/2.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

theorem gamma0_iff {n : ℕ} {γ : SL(2,ℤ)} :
    γ ∈ Gamma0 n ↔ (n : ℤ) ∣ γ 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd ..)

private theorem table :
    ∀ k : Fin 15, ∀ a : ZMod 32,
    let t := (k.val : ℤ) - 7
    let b := a*(t-a)
    b ≠ 13 ∧ (t*t < 20 → b ≠ 5) ∧ (t*t < 4 → b ≠ 1) := by decide

private theorem no_small {a d t p : ℤ}
    (hp : p = 1 ∨ p = 5 ∨ p = 13)
    (h : (a : ZMod 32) * d = p)
    (ht : t = a+d) (ht' : t*t < 4*p) : False := by
  have u : p ≤ 13 := by omega
  have lo : -8 < t := by nlinarith
  have hi : t < 8 := by nlinarith
  let k : Fin 15 := ⟨(t+7).toNat, by omega⟩
  have e : (k.val : ℤ) - 7 = t := by dsimp [k]; omega
  have v := table k (a : ZMod 32)
  dsimp only at v
  rw [e, show (t : ZMod 32) - a = d by simp [ht], h] at v
  rcases hp with rfl|rfl|rfl
  · exact v.2.2 (by linarith) (by norm_num)
  · exact v.2.1 (by linarith) (by norm_num)
  · exact v.1 (by norm_num)

private theorem fixed_core {a b c d p : ℤ} (hp : p = 1 ∨ p = 5 ∨ p = 13)
    (hc : (c : ZMod 32) = 0) (hd : a*d-b*c = p)
    (z : ℍ)
    (hz : a*(z : ℂ)+b = (z : ℂ)*(c*z+d)) :
    p = 1 ∧ b = 0 ∧ c = 0 ∧ d = a ∧ (a = 1 ∨ a = -1) := by
  have x := congrArg Complex.re hz
  have y := congrArg Complex.im hz
  simp at x y
  have tr : (a : ℝ) - d = 2*c*z.re := by
    apply mul_left_cancel₀ z.im_pos.ne'
    linear_combination y
  have ec : c = 0 := by
    by_contra hne
    apply no_small (a := a) (d := d) hp (by simp [←hd,hc]) rfl
    have h : 0 < 4*((c:ℝ)*z.im)^2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero (by exact_mod_cast hne) z.im_pos.ne'))
    have hr : ((a:ℝ)+d)*(a+d) < 4*p := by
      rw [←hd]
      push_cast
      linear_combination h + 4*(c:ℝ)*x + ((a:ℝ)-d-2*c*z.re)*tr
    exact_mod_cast hr
  subst c
  have e : a = d := by simpa [sub_eq_zero] using tr
  subst d
  have be : (b:ℝ) = 0 := by push_cast at x; linear_combination x
  have be' : b = 0 := by exact_mod_cast be
  subst b
  simp only [zero_mul,sub_zero] at hd
  subst p
  have h : a*a ≤ 13 := by omega
  have lo : -4 < a := by nlinarith
  have hi : a < 4 := by nlinarith
  interval_cases a <;> revert hp <;> decide

open Auto

theorem moeb_mul (g : GQ) (z : ℍ) :
    g 0 0 * (z : ℂ) + g 0 1 =
    (↑(g.real • z) : ℂ) * (g 1 0 * (z : ℂ) + g 1 1) := by
  rw [GQ.moeb, div_mul_cancel₀]
  simpa [denom] using denom_ne_zero g.real z

theorem stabilizer {γ : SL(2,ℤ)} (h : γ ∈ grp) {z : ℍ}
    (hz : γ • z = z) : γ = 1 ∨ γ = -1 := by
  have w := moeb_mul (GQ.int γ) z
  rw [GQ.real_int, show (γ.mapGL ℝ) • z = z from hz] at w
  have d := γ.property
  rw [Matrix.det_fin_two] at d
  obtain ⟨-,b,c,e,a⟩ :=
    fixed_core (.inl rfl) (Gamma0_mem.mp h) d z (by simpa using w)
  rcases a with a|a
  · left
    ext i j; fin_cases i <;> fin_cases j <;> simp [b,c,e,a]
  · right
    ext i j; fin_cases i <;> fin_cases j <;> simp [b,c,e,a]

theorem Key.coprime {p} (h : Key p) : Nat.Coprime 32 p := by
  rcases h with rfl|rfl <;> decide

theorem no_fixed {p : ℕ} [NeZero p] (hp : Key p) (i : Hecke.Idx p) (v : ℍ) :
    ¬ Lands (nbr i v) v := by
  rintro ⟨γ,h,hv⟩
  let A := γ • Hecke.rep i
  have w := moeb_mul A.rat v
  have hv' : A.rat.real • v = v := by
    rw [Hecke.Delta.rat_smul, map_mul, GQ.real_int, mul_smul]
    exact hv
  rw [hv'] at w
  have b : Hecke.Delta.Borel 32 A :=
    ((Hecke.Delta.borel_rep _ _).smul_iff hp.coprime).mpr h
  have d := A.property
  rw [Matrix.det_fin_two] at d
  have o : (p : ℤ) = 1 :=
    (fixed_core (.inr (by rcases hp with rfl|rfl <;> decide)) b d v
      (by simpa using w)).1
  exact hp.prime.ne_one (by exact_mod_cast o)

theorem clear_cm : Clear cm :=
  ⟨(mass_zero_iff _).mpr (fun i => no_fixed (.inl rfl) i cm),
   (mass_zero_iff _).mpr (fun i => no_fixed (.inr rfl) i cm)⟩

private theorem parity (γ : SL(2,ℤ)) (h : 2 ∣ γ 1 0) :
    2 ∣ γ 1 1 - γ 0 0 := by
  have hc : (γ 1 0 : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  have had : (γ 0 0 : ZMod 2) * γ 1 1 = 1 := by
    have d := γ.property
    rw [Matrix.det_fin_two] at d
    simpa [hc] using congrArg (Int.cast : ℤ → ZMod 2) d
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
    rw [Int.cast_sub]
    exact (show ∀ a d : ZMod 2, a*d=1 → d-a=0 by decide) _ _ had)

theorem deck_mem : deck ∈ Gamma0 16 := gamma0_iff.mpr (dvd_refl _)

theorem deck_sq_mem : deck * deck ∈ grp := by
  rw [gamma0_iff]
  decide

theorem deck_conj {γ : SL(2,ℤ)} (h : γ ∈ grp) : deck * γ * deck⁻¹ ∈ grp := by
  have c := gamma0_iff.mp h
  have e := parity γ (dvd_trans (by decide) c)
  rw [gamma0_iff, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [deck]
  omega

theorem deck_conj_iff (γ : SL(2,ℤ)) :
    deck * γ * deck⁻¹ ∈ grp ↔ γ ∈ grp := by
  refine ⟨fun h => ?_, deck_conj⟩
  have v := grp.mul_mem (grp.mul_mem (grp.inv_mem deck_sq_mem) (deck_conj h)) deck_sq_mem
  simpa [mul_assoc] using v

private theorem half_matrix {γ : SL(2,ℤ)} (h : 4 ∣ γ 1 0) :
    ∃ δ : SL(2,ℤ), δ 1 0 = γ 1 0 ∧
      (∀ i j, (δ i j : ZMod 7) = γ i j) ∧
      GQ.upper (7/2) * GQ.int γ = GQ.int δ * GQ.upper (7/2) := by
  obtain ⟨r,er⟩ := parity γ (dvd_trans (by decide) h)
  obtain ⟨s,es⟩ := h
  let A := !![γ 0 0 + 14*s, γ 0 1 + 7*r - 49*s; γ 1 0, γ 1 1 - 14*s]
  have det : A.det = 1 := by
    rw [← γ.property, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [A]
    rw [es]
    linear_combination 14*s*er
  refine ⟨⟨A,det⟩, rfl, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A, show (14:ZMod 7)=0 by decide,
      show (7:ZMod 7)=0 by decide, show (49:ZMod 7)=0 by decide]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GQ.mul_apply,A,es,show γ 1 1 = _ from sub_eq_iff_eq_add.mp er] <;> ring

theorem half_slash {n} (hn : 4 ∣ n) {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 n) :
    ∃ δ ∈ Gamma0 n, (∀ i j, (δ i j : ZMod 7) = γ i j) ∧
      ∀ (k : ℤ) (f : ℍ → ℂ),
        (fun z => f ((7/2:ℝ) +ᵥ z)) ∣[k] γ = (fun z => (f ∣[k] δ) ((7/2:ℝ) +ᵥ z)) := by
  have hc := gamma0_iff.mp h
  obtain ⟨δ,dc,e,r⟩ := half_matrix (dvd_trans (by exact_mod_cast hn) hc)
  refine ⟨δ,gamma0_iff.mpr (dc.symm ▸ hc), e, fun k f => ?_⟩
  have t := congrArg (fun g : GQ => f ∣[k] g) r
  simpa [SlashAction.slash_mul, GQ.slash_int, GQ.slash_upper] using t

theorem half_invariant {n} (hn : 4 ∣ n) {k : ℤ} {f : ℍ → ℂ}
    (hf : Invariant (Gamma0 n) k f) :
    Invariant (Gamma0 n) k (fun z => f ((7/2:ℝ) +ᵥ z)) := by
  intro γ h
  obtain ⟨δ,hd,-,e⟩ := half_slash hn h
  rw [e,hf _ hd]

/-! ## Automorphy factor -/

def factor (γ : SL(2,ℤ)) (z : ℍ) : ℂ :=
  denom (γ.mapGL ℝ) z

def jac (γ : SL(2,ℤ)) (z : ℍ) : ℂ := (factor γ z ^ 2)⁻¹

variable (γ : SL(2,ℤ)) (z : ℍ)

theorem factor_eq : factor γ z = γ 1 0 * (z : ℂ) + γ 1 1 :=
  ModularGroup.denom_apply γ z

theorem factor_ne : factor γ z ≠ 0 := denom_ne_zero (γ.mapGL ℝ) z

theorem factor_controlled : Controlled (factor γ) := Controlled.controlled_denom _

theorem jac_hol : MDiff (jac γ) :=
  ((factor_controlled γ).holo.pow _).inv (fun z => pow_ne_zero _ (factor_ne γ z))

theorem im_smul_c :
    ((γ • z).im : ℂ) = z.im / (factor γ z * conj (factor γ z)) := by
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.mul_conj]
  exact Complex.ofReal_div ..

theorem im_smul_sq :
    ((γ • z).im : ℂ)^2 = z.im^2 * jac γ z * conj (jac γ z) := by
  simp only [im_smul_c, jac, map_inv₀, map_pow]
  ring

theorem smul_deriv :
    HasDerivAt (fun w => (γ • ofComplex w : ℍ) : ℂ → ℂ) (jac γ z) z := by
  have h : ((γ.mapGL ℝ).val).det = 1 := congrArg Units.val (γ.det_mapGL (S := ℝ))
  have k := hasStrictDerivAt_smul (g := γ.mapGL ℝ) (by rw [h]; norm_num) z
  rw [h,Complex.ofReal_one,one_div] at k
  exact k.hasDerivAt

theorem slash_apply {k : ℤ} (f : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℍ) :
    (f ∣[k] γ) z = f (γ • z) * factor γ z ^ (-k) :=
  ModularForm.SL_slash_apply ..

theorem slash_zero (f : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℍ) :
    (f ∣[(0:ℤ)] γ) z = f (γ • z) := by simp [slash_apply]

theorem slash_two (f : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℍ) :
    (f ∣[(2:ℤ)] γ) z = f (γ • z) * jac γ z := by rw [slash_apply,jac,zpow_neg,zpow_ofNat]

theorem invariant_zero_iff (Λ : Subgroup SL(2,ℤ)) (f : ℍ → ℂ) :
    Invariant Λ 0 f ↔ ∀ γ ∈ Λ, ∀ z, f (γ • z) = f z := by
  simp [Invariant,funext_iff,slash_zero]

theorem continuous_smul_sl (γ : SL(2,ℤ)) : Continuous (fun z : ℍ => γ • z) :=
  continuous_id.const_smul (γ.mapGL ℝ)

theorem slash_cont {f : ℍ → ℂ} (hf : Continuous f) (k : ℤ) (γ : SL(2,ℤ)) :
    Continuous (f ∣[k] γ) := by
  rw [funext (slash_apply (k := k) f γ)]
  exact (hf.comp (continuous_smul_sl γ)).mul
    ((factor_controlled γ).holo.continuous.zpow₀ _ (fun z => Or.inl (factor_ne γ z)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift
