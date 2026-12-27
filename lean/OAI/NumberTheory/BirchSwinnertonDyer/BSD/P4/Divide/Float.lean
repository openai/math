module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



namespace Float

open Real
variable {α : Type} {u : α → ℝ}

/-! ### Translate a fixed bump -/

def base : Seam := Seam.bump (-1/200) (1/200)
def t (z : ℝ) : TimeAxis := ⟨-(4*z),1⟩
def xCut (z : ℝ) : Seam := exp z • base.left (t z)

/-- Q at time 4z. -/
def seam (z : ℝ) : Seam := (xCut z).transpose

lemma atLevel (z : ℝ) (F : Level) : (seam z).AtLevel F :=
  ((((Seam.bump_atLevel ..).left _).smul _).transpose)

private lemma apply (z : ℝ) (a : TimeAxis) :
    seam z a = exp (-a.t) * (exp z * base ((t z)⁻¹ * a⁻¹)) := by
  simp only [seam, xCut, Seam.toProfile_transpose, Seam.toProfile_smul, Seam.toProfile_left,
    Profile.transpose_apply, Profile.smul_apply, Profile.left_apply, TimeType.R, exp_neg]

lemma nonneg (z : ℝ) : 0 ≤ seam z := by
  intro a
  change 0 ≤ seam z a
  rw [apply]
  exact mul_nonneg (exp_nonneg _) (mul_nonneg (exp_nonneg _) (Seam.bump_nonneg ..))

lemma support {z : ℝ} {a : TimeAxis} (h : seam z a ≠ 0) :
    a.t ∈ Set.Icc (4*z) (4*z + 0.01) := by
  rw [apply] at h
  have g := Seam.bump_support (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  simp [t] at g
  constructor <;> linarith

lemma small (z : ℝ) (a : TimeAxis) : seam z a ≤ 200 * exp (-3*z) := by
  by_cases h : seam z a = 0
  · rw [h]; positivity
  have ha := (support h).1
  rw [apply, ← mul_assoc, ← exp_add, mul_comm 200]
  exact mul_le_mul (exp_le_exp.mpr (by linarith))
    ((Seam.bump_le _ (by norm_num) _).trans (by norm_num))
    (Seam.bump_nonneg ..) (exp_nonneg _)

lemma big (z : ℝ) : mass (rev (seam z)) = exp z := by
  change mass (xCut z).transpose.transpose = _
  rw [Seam.transpose_transpose, Seam.mass_eq, xCut, base, Seam.toProfile_smul,
    Seam.toProfile_left, Profile.mu_smul, Profile.mu_left, Seam.bump_mu _ (by norm_num), mul_one]

lemma short {z} (hz : Lin u z) : Seam.Short u (fun i => seam (z i)) :=
  ⟨_,(hz.const_mul 4).abs.add (.const _ (0.01)), fun _ _ h => by
    obtain ⟨l,r⟩ := support h
    grind⟩

private lemma base_decay : base.HasDecay (1/4) :=
  base.smooth.hasDecay (by norm_num)

private lemma decayNorm_xCut {z : ℝ} (h : 0 ≤ z) (k : ℕ) :
    (xCut z).decayNorm (1/4) k ≤ base.decayNorm (1/4) k := by
  refine ((base_decay.left (t z)).norm_smul (exp z) k).trans ?_
  rw [abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (base_decay.norm_left (t z) k) (exp_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  simp only [t, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4*z)]
  norm_num
  ring_nf
  simp

lemma weak (u : α → ℝ) {z : α → ℝ} (hz : ∀ i, 0 ≤ z i) :
    Seam.WeakCtrl u (fun i => seam (z i)) := by
  refine ⟨⟨Classical.ofNonempty, fun i => atLevel ..⟩,Seam.CtrlDecay.transpose (p :=
    fun i => xCut (z i)) ⟨fun i => (base_decay.left _).smul _, fun k => ?_⟩⟩
  exact Seam.expLin_norm_of_le (.const _ _) (fun i => decayNorm_xCut (hz i) _)

lemma controlled {z} (hz : Lin u z) (hz' : ∀ i, 0 ≤ z i) :
    Controlled u (fun i => seam (z i)) :=
  (short hz).controlled (weak u hz').level (weak u hz').decay

/-- Cost at the second end when paying at most 1 at the first. -/
private def cost (p : Seam) : ℝ := mass (rev (p.allow 1).total)

private lemma expLin_cost {p} (hp : Seam.WeakCtrl u p) :
    ExpLin u (fun i => cost (p i)) :=
  (hp.allow (d := fun _ => 1) (.const _ _)).total.rev.mass_expLin

private lemma allowance_cost (p : Ctrl u Seam) :
    ∃ a b, Allowance p a b ∧ (∀ i, a i ≤ 1) ∧ (∀ i, b i = cost (p i)) := by
  let h := p.controlled.weakCtrl.allow (d := fun _ => 1) (.const _ _)
  exact ⟨_,_,⟨_,h.fits (fun _ => Seam.allow_fits ..),rfl,rfl⟩,
    fun i => Seam.allow_mu (p i) zero_lt_one, fun i => rfl⟩

private lemma uniform (p : Ctrl u Seam) {b} (hb : ExpLin u b) :
    ∃ t, Lin u t ∧ ∀ i z, 0 ≤ z → b i + cost (p i + seam z) ≤ exp (t i) := by
  let f : α × ℝ → α := Prod.fst
  let h := expLin_cost (((p.controlled.reindex f (Lin.refl _)).weakCtrl).add
    (weak _ (z := fun i => |i.2|) (fun _ => abs_nonneg _)))
  obtain ⟨C,_,hC⟩ := (hb.comp f).add h
  refine ⟨_,((Lin.const _ 1).add (Lin.refl _).abs).const_mul C,fun i z hz => ?_⟩
  specialize hC (i,z)
  change |ell (b i + cost (p i + seam |z|))| ≤ _ at hC
  rw [abs_of_nonneg hz] at hC
  refine le_trans ?_ (exp_le_exp.mpr ((le_abs_self _).trans hC))
  rw [exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

end Float

/-! ### Directed family -/

open Real SharedCat

abbrev Edge {α : Type} (u : α → ℝ) := Cut (Ctrl u Seam)

variable {α : Type} {u : α → ℝ}
open Filter

abbrev buoy (k : Ctrl u ℝ) : Edge u :=
  ⟨⟨_,Float.controlled k.expLin.ell (fun _ => ell_nonneg _)⟩,fun _ => Float.nonneg _⟩

def port (k : Ctrl u ℝ) (i) := 4 * ell (k i)
lemma lin_port (k : Ctrl u ℝ) : Lin u (port k) := k.expLin.ell.const_mul _

lemma buoy_support {k : Ctrl u ℝ} {i z} (h : 0 < (buoy k).val i z) :
    z.t ∈ Set.Icc (port k i) (port k i + 0.01) := Float.support h.ne'

lemma buoy_mass (k : Ctrl u ℝ) : k ≤ mass (rev (buoy k).val) := by
  intro i
  refine le_trans ?_ (Float.big _).ge
  rw [exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

lemma buoy_short (k : Ctrl u ℝ) : Seam.Short u (buoy k).val :=
  Float.short k.expLin.ell

lemma late {a} (ha : Lin u a) :
    ∀ᶠ k : Ctrl u ℝ in atTop, a ≤ port k := by
  let b : Ctrl u ℝ := ⟨_,ha.exp⟩
  filter_upwards [eventually_ge_atTop b] with k hk i
  have : a i ≤ ell (k i) := by
    rw [← exp_le_exp,exp_ell]
    exact (hk i).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  unfold port
  linarith [ell_nonneg (k i)]

lemma low {a} (ha : ExpLin u a) (h : ∀ i, 0 < a i) :
    ∀ᶠ k : Ctrl u ℝ in atTop, ∀ i z, (buoy k).val i z ≤ (a i)⁻¹ := by
  let b : Ctrl u ℝ := ⟨_,(ExpLin.const _ 200).mul ha⟩
  filter_upwards [eventually_ge_atTop b] with k hk i z
  refine (Float.small _ _).trans ?_
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (exp_pos _) (h i), one_mul]
  refine (hk i).trans (le_trans (b := exp (ell (k i))) ?_ ?_)
  · rw [exp_ell]; exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  · exact exp_le_exp.mpr (by linarith [ell_nonneg (k i)])

/-- A short edge ('Q') beyond a prescribed time. The new seam can
be billed out of the new mass, with prescribed excess at the
second end. -/
theorem floats (p : Ctrl u Seam) (b : Ctrl u ℝ) :
    ∀ᶠ k : Ctrl u ℝ in atTop,
      ∃ a d, Allowance (p + (buoy k).val) a d ∧
        (∀ i, a i ≤ 1) ∧ b + d ≤ mass (rev (buoy k).val) := by
  obtain ⟨r,hr,hb⟩ := Float.uniform p b.expLin
  filter_upwards [eventually_ge_atTop (⟨_,hr.exp⟩ : Ctrl u ℝ)] with k hk
  obtain ⟨a,d,h,h1,hd⟩ := Float.allowance_cost (p+(buoy k).val)
  refine ⟨a,d,h,h1,le_trans ?_ (hk.trans (buoy_mass k))⟩
  intro i
  change b i + d i ≤ _
  rw [hd]
  exact hb i _ (ell_nonneg _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
