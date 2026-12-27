module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Uniform

/-!
# A distribution identity

Normalized quotients of ℘-differences at a half-period,
along a finite-kernel map between complex tori.
We work directly with lattices (and representatives in ℂ).
The proof uses cancellation of zeros and poles.

Also notation for working modulo lattices.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P6.CAL.X

open Modular.GF Ell UpperHalfPlane

variable {τ τ' : ℍ}

@[expose] public section

abbrev Tor (τ : ℍ) := ℂ ⧸ (lattice τ).toAddSubgroup
def cl (τ : ℍ) : ℂ →+ Tor τ := QuotientAddGroup.mk' _

variable {D z w : ℂ}

lemma cl_zero : cl τ z = 0 ↔ z ∈ lattice τ := QuotientAddGroup.eq_zero_iff ..
lemma cl_eq : cl τ z = cl τ w ↔ z - w ∈ lattice τ := by
  rw [← sub_eq_zero, ← map_sub, cl_zero]

lemma x_congr (e : cl τ z = cl τ w) : x τ z = x τ w := x_eq (cl_eq.mp e)

lemma x_eq_iff (hz : cl τ z ≠ 0) (hw : cl τ w ≠ 0) :
    x τ z = x τ w ↔ cl τ z = cl τ w ∨ cl τ z = -cl τ w := by
  rw [x_fiber (cl_zero.not.mp hz) (cl_zero.not.mp hw), cl_eq,
    ← add_eq_zero_iff_eq_neg, ← map_add, cl_zero]

def diff (τ : ℍ) (D z : ℂ) : ℂ := x τ z - x τ D

structure Half (τ : ℍ) (D : ℂ) : Prop where
  ne : cl τ D ≠ 0
  double : cl τ D + cl τ D = 0

structure Away (τ : ℍ) (D z : ℂ) : Prop where
  regular : cl τ z ≠ 0
  other : cl τ z ≠ cl τ D

lemma Half.y_eq (h : Half τ D) : y τ D = 0 := by
  rw [y_zero_iff, ← cl_zero, map_add, h.double]

lemma Half.cubic (h : Half τ D) : x τ D ^ 3 + A τ * x τ D + B τ = 0 := by
  rw [← Ell.cubic (cl_zero.not.mp h.ne), h.y_eq]; ring

lemma Half.neg_eq (h : Half τ D) : -cl τ D = cl τ D :=
  (add_eq_zero_iff_eq_neg.mp h.double).symm

lemma Half.diff_ne (h : Half τ D) (e : Away τ D z) : diff τ D z ≠ 0 := by
  rw [diff, Ne, sub_eq_zero, x_eq_iff e.regular h.ne, h.neg_eq, or_self]
  exact e.other

lemma Away.sub (e : Away τ D z) (h : Half τ D) : Away τ D (z - D) := by
  constructor
  · rw [map_sub]
    exact sub_ne_zero.mpr e.other
  · rw [map_sub, Ne, sub_eq_iff_eq_add, h.double]
    exact e.regular

/-- Scaling a, with enumerated kernel on the tori.
This includes (implicitly) respecting the lattices. -/
structure Kernel (τ τ' : ℍ) (a : ℂ) {ι : Type} (w : ι → ℂ) : Prop where
  ne : a ≠ 0
  inj : Function.Injective (cl τ ∘ w)
  iff (z : ℂ) : cl τ' (a * z) = 0 ↔ ∃ i, cl τ z = cl τ (w i)

namespace Kernel
variable {ι : Type} {w : ι → ℂ} {a : ℂ}

lemma map_null (h : Kernel τ τ' a w) (hz : cl τ z = 0) : cl τ' (a*z) = 0 := by
  rw [h.iff, hz, ← map_zero (cl τ), ← h.iff, mul_zero, map_zero]

lemma map (h : Kernel τ τ' a w) (e : cl τ D = cl τ z) :
    cl τ' (a*D) = cl τ' (a*z) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  exact h.map_null (by rw [map_sub, e, sub_self])

lemma fiber (h : Kernel τ τ' a w) (z D : ℂ) :
    cl τ' (a*z) = cl τ' (a*D) ↔ ∃ i, cl τ (z + w i) = cl τ D := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← mul_sub, h.iff]
  exact exists_congr fun i => by rw [map_add, map_sub, sub_eq_iff_eq_add', eq_comm]

lemma above (h : Kernel τ τ' a w) (hz : cl τ' (a*z) ≠ 0) (i : ι) :
    cl τ (z+w i) ≠ 0 := by
  rw [← map_zero (cl τ'), ← mul_zero a] at hz
  intro e
  exact hz ((h.fiber ..).mpr ⟨i, by rw [e, _root_.map_zero]⟩)

end Kernel

end

open Filter Topology

variable {D z : ℂ}

open Classical in
def mark (τ : ℍ) (z D : ℂ) : ℤ := if cl τ z = cl τ D then 2 else 0

lemma mer_x : Meromorphic (x τ) :=
  (pair τ).meromorphic_weierstrassP.div (fun _ => analyticAt_const.meromorphicAt)

lemma mer_diff : Meromorphic (diff τ D) :=
  mer_x.sub (fun _ => analyticAt_const.meromorphicAt)

lemma ana_diff (hz : cl τ z ≠ 0) : AnalyticAt ℂ (diff τ D) z :=
  (analytic_x (cl_zero.not.mp hz)).sub analyticAt_const

lemma lower_bound (h : Half τ D) (z : ℂ) :
    ↑(mark τ z D - mark τ z 0) ≤ meromorphicOrderAt (diff τ D) z := by
  classical
  unfold mark
  rw [map_zero]
  by_cases hz : cl τ z = 0
  · rw [hz, _root_.ite_eq_left rfl, _root_.ite_eq_right (Ne.symm h.ne), zero_sub]
    have hx : meromorphicOrderAt (x τ) z = -2 := by
      rw [show x τ = _ * (pair τ).weierstrassP from
        funext fun z => div_eq_inv_mul ..]
      rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const
        (inv_ne_zero (pow_ne_zero _ rho_ne))]
      exact (pair τ).order_weierstrassP z (cl_zero.mp hz)
    have he : diff τ D = x τ + fun _ => -x τ D :=
      funext fun _ => sub_eq_add_neg ..
    rw [he]
    refine le_trans ?_ (meromorphicOrderAt_add (mer_x z) analyticAt_const.meromorphicAt)
    rw [hx]
    exact le_min le_rfl ((by decide : (↑(-2:ℤ) : WithTop ℤ) ≤ 0).trans
      analyticAt_const.meromorphicOrderAt_nonneg)
  rw [_root_.ite_eq_right hz, sub_zero]
  split
  case isFalse => exact (ana_diff hz).meromorphicOrderAt_nonneg
  rename_i he
  rw [(ana_diff hz).meromorphicOrderAt_eq]
  have ge : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt (diff τ D) z := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ana_diff hz)]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, diff, x_congr he, sub_self]
    · have hy := (y_eq (cl_eq.mp he)).trans h.y_eq
      rw [iteratedDeriv_one]
      exact ((deriv_x (cl_zero.not.mp hz)).sub_const _).deriv.trans (by rw [hy, mul_zero])
  exact (ENat.monotone_map_iff.mpr Nat.mono_cast ge : ENat.map _ _ ≤ (_ : WithTop ℤ))

lemma sum_mark {ι : Type} [Fintype ι] {a} {w : ι → ℂ}
    (h : Kernel τ τ' a w) (z D : ℂ) :
    ∑ i, mark τ (z+w i) D = mark τ' (a*z) (a*D) := by
  classical
  unfold mark
  split
  · rename_i e
    obtain ⟨i, hi⟩ := (h.fiber ..).mp e
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), _root_.ite_eq_left hi]
    intro j _ hj
    rw [← hi, map_add, map_add, _root_.ite_eq_right]
    exact fun he => hj (h.inj (add_left_cancel he))
  · rename_i e
    exact Finset.sum_eq_zero fun i _ => _root_.ite_eq_right fun hi => e ((h.fiber ..).mpr ⟨i,hi⟩)

lemma constancy {F : ℂ → ℂ} (h : ∀ z, MeromorphicAt F z ∧ 0 ≤ meromorphicOrderAt F z)
    (per : ∀ z w, w ∈ lattice τ → F (z+w) = F z)
    (z w : ℂ) (hz : AnalyticAt ℂ F z) (hw : AnalyticAt ℂ F w) :
    F z = F w := by
  choose g ha he using fun a => (h a).1.meromorphicOrderAt_nonneg_iff.mp (h a).2
  let G := fun a => g a a
  have lim (a) : Tendsto F (𝓝[≠] a) (𝓝 (G a)) :=
    (ha a).continuousAt.continuousWithinAt.tendsto.congr' (he a).symm
  have matchAt {a} (h : AnalyticAt ℂ F a) : F a = G a :=
    tendsto_nhds_unique h.continuousAt.continuousWithinAt.tendsto (lim a)
  have dif : Differentiable ℂ G := by
    intro a
    refine (ha a).differentiableAt.congr_of_eventuallyEq ?_
    have nn (b : ℂ) : ∀ᶠ c in 𝓝[≠] b, c ∈ ({a} : Set ℂ)ᶜ := by
      by_cases e : b = a
      · subst b; exact self_mem_nhdsWithin
      · exact eventually_nhdsWithin_of_eventually_nhds
          (isOpen_compl_singleton.mem_nhds e)
    filter_upwards [(eventuallyEq_nhdsWithin_iff.mp (he a)).eventually_nhds,
      (ha a).eventually_analyticAt] with b hb hab
    apply tendsto_nhds_unique (lim b)
    refine hab.continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [nn b, eventually_nhdsWithin_of_eventually_nhds hb] with c hc hc'
    exact (hc' hc).symm
  rw [matchAt hz, matchAt hw]
  apply dif.apply_eq_apply_of_bounded
  refine (IsZLattice.isCompact_range_of_periodic (lattice τ) G dif.continuous ?_).isBounded
  intro z w hw
  have t : Tendsto (· + w) (𝓝[≠] z) (𝓝[≠] (z+w)) :=
    (continuousAt_id.add_const w).continuousWithinAt.tendsto_nhdsWithin
      (fun _ e h => e (add_right_cancel h))
  exact tendsto_nhds_unique (((lim _).comp t).congr (fun z => per z w hw)) (lim z)

variable {ι : Type} [Fintype ι] {w : ι → ℂ} {a D' : ℂ}

/-- Pole cancellation identity. -/
lemma paired (h : Kernel τ τ' a w) (d : Half τ D) (d' : Half τ' D')
    (hd : cl τ' (a*D) = cl τ' D')
    {p q} (hp : Away τ' D' (a*p)) (hq : Away τ' D' (a*q)) :
    (∏ i, diff τ D (p+w i)) * diff τ' D' (a*p-D') =
    (∏ i, diff τ D (q+w i)) * diff τ' D' (a*q-D') := by
  let f (i : ι) := diff τ D ∘ (· + w i)
  let g := diff τ' D' ∘ (fun z => a*z-D')
  let F := (∏ i, f i) * g
  have ana {z} (hz : Away τ' D' (a*z)) : AnalyticAt ℂ F z :=
    (Finset.analyticAt_prod (f := f) _ (fun i _ =>
      (ana_diff (h.above hz.regular i)).comp (f := (· + w i)) (by fun_prop))).mul
        ((ana_diff (hz.sub d').regular).comp (f := fun z => a*z-D') (by fun_prop))
  suffices F p = F q by
    simpa only [F,f,g,Pi.mul_apply,Finset.prod_apply, Function.comp_apply] using this
  apply constancy (τ := τ) _ _ _ _ (ana hp) (ana hq)
  · intro z
    have fm (i) : MeromorphicAt (f i) z := (mer_diff _).comp_analyticAt (by fun_prop)
    have gm : MeromorphicAt g z := (mer_diff _).comp_analyticAt (by fun_prop)
    have pm : MeromorphicAt (∏ i, f i) z := .prod (fun i _ => fm i)
    refine ⟨pm.mul gm, ?_⟩
    rw [meromorphicOrderAt_mul pm gm, meromorphicOrderAt_prod (fun i _ => fm i),
      meromorphicOrderAt_comp_of_deriv_ne_zero (g := fun z => a*z-D')
        (by fun_prop) (by simp [h.ne])]
    have lb (i) : ↑(mark τ (z+w i) D - mark τ (z+w i) 0) ≤ meromorphicOrderAt (f i) z := by
      rw [meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)]
      exact lower_bound d _
    refine le_trans ?_ (add_le_add (Finset.sum_le_sum (fun i _ => lb i)) (lower_bound d' _))
    rw [← WithTop.coe_sum, ← WithTop.coe_add, Finset.sum_sub_distrib,
      sum_mark h, sum_mark h]
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    classical
    simp [mark, hd, sub_eq_iff_eq_add, d'.double]
  · intro z x hx
    have he := cl_zero.mpr hx
    simp only [F, Pi.mul_apply, Finset.prod_apply, f, g, Function.comp_apply, diff]
    refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) ?_
    · rw [x_congr (by simp [he] : cl τ (z+x+w i) = cl τ (z+w i))]
    · rw [x_congr (by simp [mul_add, h.map_null he] :
        cl τ' (a*(z+x)-D') = cl τ' (a*z-D'))]

public lemma unit_kernel (τ : ℍ) : Kernel τ τ 1 (fun _ : Unit => 0) where
  ne := one_ne_zero
  inj := Function.injective_of_subsingleton _
  iff z := by simp

public lemma push_pair (d : Half τ D) {p q} (hp : Away τ D p) (hq : Away τ D q) :
    diff τ D p * diff τ D (p-D) = diff τ D q * diff τ D (q-D) := by
  simpa using paired (unit_kernel τ) d d (by simp)
    (p := p) (q := q) (by simpa) (by simpa)

public lemma push (h : Kernel τ τ' a w) (d : Half τ D) (d' : Half τ' D')
    (hd : cl τ' (a*D) = cl τ' D')
    {p q} (hp : Away τ' D' (a*p)) (hq : Away τ' D' (a*q)) :
    (∏ i, diff τ D (p+w i) / diff τ D (q+w i)) =
      diff τ' D' (a*p) / diff τ' D' (a*q) := by
  have hq' (i) : Away τ D (q+w i) :=
    ⟨h.above hq.regular i, fun e => hq.other (((h.fiber ..).mpr ⟨i,e⟩).trans hd)⟩
  rw [Finset.prod_div_distrib,
    div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => d.diff_ne (hq' i)) (d'.diff_ne hq)]
  apply mul_right_cancel₀ (d'.diff_ne (hp.sub d'))
  rw [mul_right_comm, paired h d d' hd hp hq, mul_right_comm (diff τ' D' (a*p)),
    push_pair d' hp hq]
  ring

end BSD.P6.CAL.X
end

/-!
# Legendre parameters and duplication

Torsion marks:
* O = 1/2, N = τ/2, T = O + N;
* R = τ/4.
Take the coordinate u with double pole at zero, u(N)=0, u(O)=1.
Write
* λ = u(T);
* s = −u(R).

Then s² = λ, u(R+O)=s, λ(τ/2)=4s/(1+s)².

At the end we also record the behavior of s under an isogeny
carrying O,N,R, as a product over the kernel.
-/

@[expose] public noncomputable section

namespace BSD.P6.CAL.X

open Modular.GF Ell UpperHalfPlane

lemma cl_frac (τ : ℍ) (m : ℕ) [NeZero m] (a b : ℤ) (z : ℂ)
    (e : (a*(τ : ℂ) + b) / m = z) :
    cl τ z = 0 ↔ (m:ℤ) ∣ a ∧ (m:ℤ) ∣ b := by
  rw [cl_zero, ← e, frac_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma cl_eq_frac (τ : ℍ) (m : ℕ) [NeZero m] (a b : ℤ) (z w : ℂ)
    (e : (a*(τ : ℂ) + b) / m = z - w) :
    cl τ z = cl τ w ↔ (m:ℤ) ∣ a ∧ (m:ℤ) ∣ b := by
  rw [← sub_eq_zero, ← map_sub, cl_frac τ m a b _ e]

def O : ℂ := 1 / 2

variable (τ : ℍ)

def N : ℂ := (τ : ℂ) / 2
def T : ℂ := O + N τ
def R : ℂ := (τ : ℂ) / 4
def u (z : ℂ) : ℂ := diff τ (N τ) z / diff τ (N τ) O
def lam : ℂ := u τ (T τ)
def s : ℂ := -u τ (R τ)

lemma half_O : Half τ O where
  ne := by rw [Ne, cl_frac τ 2 0 1 _ (by norm_num [O])]; decide
  double := by rw [← map_add, cl_frac τ 1 0 1 _ (by norm_num [O])]; decide

lemma half_N : Half τ (N τ) where
  ne := by rw [Ne, cl_frac τ 2 1 0 _ (by norm_num [N])]; decide
  double := by
    rw [← map_add, cl_frac τ 1 1 0 _ (by unfold N; push_cast; ring)]
    decide

lemma ne_NO : cl τ (N τ) ≠ cl τ O := by
  rw [Ne, cl_eq_frac τ 2 1 (-1) _ _ (by unfold N O; push_cast; ring)]
  decide

lemma half_T : Half τ (T τ) where
  ne := by
    rw [T, map_add, Ne, add_eq_zero_iff_eq_neg, (half_N τ).neg_eq]
    exact Ne.symm (ne_NO τ)
  double := by rw [T, map_add, add_add_add_comm, (half_O τ).double, (half_N τ).double, add_zero]

lemma ne_TO : cl τ (T τ) ≠ cl τ O := by
  rw [T, map_add, Ne, add_eq_left]
  exact (half_N τ).ne

lemma ne_TN : cl τ (T τ) ≠ cl τ (N τ) := by
  rw [T, map_add, Ne, add_eq_right]
  exact (half_O τ).ne

lemma away_NO : Away τ (N τ) O := ⟨(half_O τ).ne, (ne_NO τ).symm⟩
lemma dbl_R : cl τ (R τ) + cl τ (R τ) = cl τ (N τ) := by
  rw [← map_add]; congr 1; unfold R N; ring

lemma dbl_RO :
    cl τ (R τ + O) + cl τ (R τ + O) = cl τ (N τ) := by
  rw [map_add, add_add_add_comm, dbl_R, (half_O τ).double, add_zero]

lemma quarter_away {z : ℂ} (hz : cl τ z + cl τ z = cl τ (N τ))
    {D} (hd : Half τ D) : Away τ D z where
  regular e := (half_N τ).ne (by rw [← hz,e,add_zero])
  other e := (half_N τ).ne (by rw [← hz,e,hd.double])

lemma den_ne : diff τ (N τ) O ≠ 0 := (half_N τ).diff_ne (away_NO τ)

lemma diff_O (z : ℂ) : diff τ O z = (u τ z - 1) * diff τ (N τ) O := by
  rw [u, sub_mul, div_mul_cancel₀ _ (den_ne τ), diff, diff, diff]
  ring

lemma lam_ne_zero : lam τ ≠ 0 :=
  div_ne_zero ((half_N τ).diff_ne ⟨(half_T τ).ne, ne_TN τ⟩) (den_ne τ)

lemma lam_ne_one : lam τ ≠ 1 := by
  have h : diff τ O (T τ) ≠ 0 := (half_O τ).diff_ne ⟨(half_T τ).ne, ne_TO τ⟩
  rw [lam]
  intro e
  exact h (by rw [diff_O, e, sub_self, zero_mul])

lemma quarter_flip {z : ℂ} (hz : cl τ z + cl τ z = cl τ (N τ)) :
    x τ (z + N τ) = x τ z := by
  rw [← x_neg τ z]
  apply x_congr
  rw [map_add, map_neg, ← (half_N τ).neg_eq, ← hz]
  abel

lemma quarter_sq {z : ℂ} (hz : cl τ z + cl τ z = cl τ (N τ)) :
    u τ z ^ 2 = lam τ := by
  have hz' : diff τ (N τ) (z - N τ) = diff τ (N τ) z := by
    rw [diff, diff, ← quarter_flip τ hz, x_congr (z := z - N τ) (w := z + N τ) ?_]
    rw [sub_eq_add_neg, map_add, map_add, map_neg, (half_N τ).neg_eq]
  have ho : diff τ (N τ) (O - N τ) = diff τ (N τ) (T τ) := by
    rw [diff, diff, x_congr (z := O - N τ) (w := T τ) ?_]
    rw [T, sub_eq_add_neg, map_add, map_add, map_neg, (half_N τ).neg_eq]
  have h := push_pair (half_N τ) (quarter_away τ hz (half_N τ)) (away_NO τ)
  rw [hz', ho] at h
  rw [lam, u, u, div_pow, sq, h, sq, mul_div_mul_left _ _ (den_ne τ)]

lemma s_sq : s τ ^ 2 = lam τ := by rw [s, neg_sq, quarter_sq τ (dbl_R τ)]

lemma s_ne_zero : s τ ≠ 0 :=
  fun e => lam_ne_zero τ (by rw [← s_sq,e]; ring)

lemma one_plus_s : 1 + s τ ≠ 0 :=
  fun e => lam_ne_one τ (by rw [← s_sq, eq_neg_of_add_eq_zero_right e]; ring)

lemma s_sub_one : s τ - 1 ≠ 0 :=
  fun e => lam_ne_one τ (by rw [← s_sq, sub_eq_zero.mp e]; ring)

lemma u_RO : u τ (R τ + O) = s τ := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp ((quarter_sq τ (dbl_RO τ)).trans
    (quarter_sq τ (dbl_R τ)).symm)).resolve_left ?_
  rw [u, u, div_left_inj' (den_ne τ), diff, diff, sub_left_inj, x_eq_iff
    (quarter_away τ (dbl_RO τ) (half_O τ)).regular
    (quarter_away τ (dbl_R τ) (half_O τ)).regular, not_or, map_add]
  constructor
  · rw [add_eq_left]; exact (half_O τ).ne
  · intro e
    apply (half_T τ).ne
    rw [T, map_add, ← dbl_R, ← add_assoc, add_comm (cl τ O), e, neg_add_cancel]

variable (τ' : ℍ)

lemma lower_kernel (e : (τ' : ℂ) = N τ) :
    Kernel τ τ' 1 (fun b : Bool => if b then N τ else 0) where
  ne := one_ne_zero
  inj := by
    rintro (_|_) (_|_) <;> simp [(half_N τ).ne, Ne.symm (half_N τ).ne]
  iff z := by
    rw [one_mul, cl_zero, mem_lattice, e]
    simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, cl_eq, sub_zero, mem_lattice]
    constructor
    · rintro ⟨m,n,rfl⟩
      obtain ⟨k,rfl⟩|⟨k,rfl⟩ := Int.even_or_odd m
      · exact .inl ⟨k,n,by unfold N; push_cast; ring⟩
      · exact .inr ⟨k,n,by unfold N; push_cast; ring⟩
    · rintro (⟨m,n,rfl⟩|⟨m,n,h⟩)
      · exact ⟨2*m,n,by unfold N; push_cast; ring⟩
      · rw [← (eq_sub_iff_add_eq.mp h)]
        exact ⟨2*m+1,n,by unfold N; push_cast; ring⟩

lemma lower_lambda (e : (τ' : ℂ) = (τ : ℂ) / 2) :
    lam τ' = 4 * s τ / (1 + s τ)^2 := by
  have hr : 1 * R τ = N τ' := by unfold R N; rw [e]; ring
  have ht : 1 * (R τ + O) = T τ' := by rw [T,mul_add,hr,one_mul,add_comm]
  have h := push (lower_kernel τ τ' e) (half_O τ) (half_O τ') (by simp)
    (p := R τ + O) (q := R τ)
    (by rw [ht]; exact ⟨(half_T τ').ne, ne_TO τ'⟩)
    (by rw [hr]; exact ⟨(half_N τ').ne, ne_NO τ'⟩)
  have flip {z} (hz : cl τ z + cl τ z = cl τ (N τ)) :
      diff τ O (z + N τ) = diff τ O z := by rw [diff,diff,quarter_flip τ hz]
  have hr' : u τ (R τ) = -s τ := (neg_neg _).symm
  have hn : u τ' (N τ') = 0 := by simp [u,diff]
  simp only [ht, hr, Fintype.prod_bool, Bool.false_eq_true, ↓reduceIte, add_zero,
    flip (dbl_RO τ), flip (dbl_R τ)] at h
  rw [diff_O τ, diff_O τ (R τ), mul_div_mul_right _ _ (den_ne τ), u_RO, hr',
    diff_O τ', diff_O τ' (N τ'), mul_div_mul_right _ _ (den_ne τ'), hn,
    ← lam, zero_sub, div_neg, div_one,
    show -s τ - 1 = -(1+s τ) by ring, div_neg, neg_mul_neg, ← sq, div_pow] at h
  rw [div_eq_iff (pow_ne_zero _ (one_plus_s τ))] at h
  rw [eq_div_iff (pow_ne_zero _ (one_plus_s τ))]
  linear_combination h

/-- Carrying the marks, thus in particular a lattice map. -/
structure Sends (k : ℂ) : Prop where
  old : cl τ' (k*O) = cl τ' O
  half : cl τ' (k*R τ) = cl τ' (R τ') ∨ cl τ' (k*R τ) = -cl τ' (R τ')

lemma sends_self : Sends τ τ 1 where
  old := by simp
  half := Or.inl (by simp)

namespace Sends

variable {τ τ'} {k : ℂ}

lemma double (h : Sends τ τ' k) :
    cl τ' (k*R τ) + cl τ' (k*R τ) = cl τ' (N τ') := by
  rcases h.half with e|e
  · rw [e,dbl_R]
  · rw [e,← neg_add,dbl_R,(half_N τ').neg_eq]

lemma fresh (h : Sends τ τ' k) : cl τ' (k*N τ) = cl τ' (N τ') := by
  rw [← h.double, ← map_add, ← mul_add, show R τ + R τ = N τ by unfold R N; ring]

lemma map_null (h : Sends τ τ' k) {z : ℂ} (hz : cl τ z = 0) : cl τ' (k*z) = 0 := by
  rw [cl_zero,mem_lattice] at hz
  obtain ⟨m,n,rfl⟩ := hz
  rw [show k * (m*(τ:ℂ) + n) = m • (k*N τ + k*N τ) + n • (k*O+k*O) by
    unfold O N; simp only [zsmul_eq_mul]; ring]
  rw [map_add, map_zsmul, map_zsmul, map_add, map_add, h.fresh, h.old,
    (half_N τ').double, (half_O τ').double, smul_zero, smul_zero, add_zero]

lemma map (h : Sends τ τ' k) {z w : ℂ} (eq : cl τ z = cl τ w) :
    cl τ' (k*z) = cl τ' (k*w) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  exact h.map_null (by rw [map_sub, eq, sub_self])

lemma comp {τ'' : ℍ} {k' : ℂ} (h' : Sends τ' τ'' k') (h : Sends τ τ' k) :
    Sends τ τ'' (k'*k) where
  old := by rw [mul_assoc,h'.map h.old,h'.old]
  half := by
    rw [mul_assoc]
    rcases h.half with e|e
    · rw [h'.map e]; exact h'.half
    rw [← map_neg] at e
    rw [h'.map e, mul_neg, map_neg, neg_inj, neg_eq_iff_eq_neg, or_comm]
    exact h'.half

lemma half_regular (h : Sends τ τ' k) : Away τ' (N τ') (k*R τ) :=
  quarter_away τ' h.double (half_N τ')

lemma old_regular (h : Sends τ τ' k) : Away τ' (N τ') (k*O) :=
  ⟨by rw [h.old]; exact (away_NO τ').regular,
    by rw [h.old]; exact (away_NO τ').other⟩

/-- The Legendre parameter s as a product over the kernel
of a map carrying the three marks (R only up to sign). -/
lemma product (h : Sends τ τ' k) {ι : Type} [Fintype ι] {w : ι → ℂ}
    (g : Kernel τ τ' k w) :
    s τ' = -∏ i, diff τ (N τ) (R τ+w i) / diff τ (N τ) (O+w i) := by
  have hx : x τ' (k*R τ) = x τ' (R τ') :=
    (x_eq_iff h.half_regular.regular
      (quarter_away τ' (dbl_R τ') (half_N τ')).regular).mpr h.half
  rw [push g (half_N τ) (half_N τ') h.fresh h.half_regular h.old_regular,
    diff, diff, hx, x_congr h.old]
  rfl

end Sends

end BSD.P6.CAL.X

end
end OAI.NumberTheory.BirchSwinnertonDyer
