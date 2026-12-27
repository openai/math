module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output

/-!
# Resonance calculation: dividing columns and the factorial correction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


namespace ColumnDisc

variable (D)

/-- Resonant divisor to adjust a column by. The chosen scale is convenient for
preserving both the BK frame and the normalization of the factorial correction. -/
def resonator (k : ℤ) : D.R :=
  if k = 0 then D.w * algebraMap ℚ_[p] D.R (gammaLog p)⁻¹ else 1

def remainder (k : ℤ) : D.R :=
  if k = 0 then divLog p D.w else ell p D.w + k

lemma resonator_top (k) : D.top (D.resonator k) ≠ 0 := by
  unfold resonator
  split
  · rw [map_mul, D.top_w, AlgHomClass.commutes]
    exact mul_ne_zero D.b_ne ((map_ne_zero _).mpr (inv_ne_zero (gammaLog_ne p)))
  · rw [map_one]
    exact one_ne_zero

lemma decomposition (k : ℤ) :
    ell p D.w + k = D.resonator k * D.remainder k := by
  unfold resonator remainder
  split
  · subst k
    rw [Int.cast_zero, add_zero, ell, Algebra.smul_def, ← divLog_mul p D.small]
    ring
  · rw [one_mul]

lemma remainder_bot (k) :
    D.bot (D.remainder k) ≠ 0 ∧
    pitch p (D.bot (D.remainder k)) = Padic.valuation (k : ℚ_[p]) := by
  unfold remainder
  split
  · subst k
    have h : D.bot (divLog p D.w) = divLog p (D.bot D.w) :=
      map_divLog p D.bot.toAlgHom D.bot.cont D.small
    rw [h,D.bot_w,divLog_zero]
    simp
  · rw [D.bottom_shift]
    refine ⟨by exact_mod_cast ‹k ≠ 0›, ?_⟩
    rw [← pitch_padic, ← pitch_algebraMap p K (k : ℚ_[p]), map_intCast]

lemma prod_resonator {k : ℤ} (hk : 0 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∏ j : Fin n, D.resonator (k + j.val) = D.resonator k := by
  obtain _|n := n
  · omega
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ]
  convert mul_one _
  exact Finset.prod_eq_one fun j _ => _root_.ite_eq_right (by omega)

end ColumnDisc

variable {ι : Type} [Fintype ι]

/-- Fee factors as given by PG. -/
abbrev shiftFees (n : ℕ) (w : ι → ℤ) {R : Type} [NormedCommRing R]
    [NormedAlgebra ℚ_[p] R] (x : R) (ik : ι × Fin n) : R :=
  ell p x + ((w ik.1 : R) + ik.2.val)

namespace Lamp

variable (l : Lamp p) (n : ℕ) (w : ι → ℤ)

omit [Fintype ι] in
lemma fees_b (ik) : shiftFees (p := p) n w l.b ik ≠ 0 := by
  simpa using l.shift_ne (w ik.1 + ik.2.val)

omit [Fintype ι] in
lemma fees_w (ik) : shiftFees (p := p) n w l.D.w ik ≠ 0 := by
  simpa using l.disc_shift_ne (w ik.1 + ik.2.val)

lemma fee_product (hw : ∀ i, 0 ≤ w i) (hn : 1 ≤ n) :
    let j := ∏ ik, shiftFees (p := p) n w l.D.w ik
    ∃ j₀ : l.D.R, j = (∏ i, l.D.resonator (w i)) * j₀ ∧
      l.D.Away j₀ ∧
      pitch p (l.D.bot j₀) = toll p n w ∧
      pitch p (l.D.top j) = n * Fintype.card ι * pitch p (ell p l.b) := by
  let m (ik : ι × Fin n) := w ik.1 + ik.2.val
  have eq (ik) : shiftFees (p := p) n w l.D.w ik = ell p l.D.w + m ik := by simp [shiftFees,m]
  simp only [eq]
  refine ⟨∏ ik, l.D.remainder (m ik), ?_, ⟨?_,?_⟩, ?_, ?_⟩
  · simp only [l.D.decomposition, Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type]
    simp [m,l.D.prod_resonator (hw _) hn]
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => (l.D.remainder_bot _).1
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro ik _
    have h := l.top_shift_ne (m ik)
    rw [l.D.decomposition,map_mul,mul_ne_zero_iff] at h
    exact h.2
  · rw [map_prod,pitch_prod p (fun _ _ => (l.D.remainder_bot _).1)]
    simp only [(l.D.remainder_bot _).2]
    rw [Fintype.sum_prod_type]
    simp [m,toll,← Fin.sum_univ_eq_sum_range]
  · rw [map_prod,pitch_prod p (fun _ _ => l.top_shift_ne _)]
    simp only [l.top_shift_pitch]
    simp [mul_comm]

end Lamp

namespace Tray

variable {A B : Tray D}

/-- BK test at weight `k` on a bottom vector `a` with desired output `z`. When
there is resonance, the PG rule is "after dividing on the disc then specializing,
agree with desired value (scaled) modulo bottom-map image". We will improve this
to actual equality by adjusting the disc lift. -/
def Sounds (A B : Tray D)
    (f : Trio.Hom A.disc B.disc) (g : Trio.Hom A.bot B.bot)
    (k : ℤ) (a : A.bot.H1) (z : B.bot.H1) : Prop :=
  if k = 0 then
    g.h1 a = 0 ∧
    ∀ x y, A.low.h1 x = a → f.h1 x = D.w • y →
      B.low.h1 y - algebraMap ℚ_[p] K (gammaLog p)⁻¹ • z ∈ LinearMap.range g.h1
  else g.h1 a = z

private lemma lift_resonant (ha : A.Ready) (hb : B.Ready)
    (f : A.Hom B) (k : ℤ) (a : A.bot.H1) (z : B.bot.H1)
    (h : Sounds A B f.disc f.bot k a z) (a' : A.top.H1) :
    ∃ u v, A.low.h1 u = a ∧ A.high.h1 u = a' ∧ B.low.h1 v = z ∧
      f.disc.h1 u = D.resonator k • v := by
  obtain ⟨x,hx,hx'⟩ := ha.lift a a'
  have h₀ : B.low.h1 (f.disc.h1 x) = f.bot.h1 a := by rw [f.low,hx]
  unfold Sounds at h
  unfold ColumnDisc.resonator
  split at h
  case isFalse hn =>
    exact ⟨x,_,hx,hx',h₀.trans h, by rw [_root_.ite_eq_right hn, one_smul]⟩
  simp only [_root_.ite_eq_left ‹k = 0›]
  obtain ⟨y,hy⟩ := hb.w_divides (h₀.trans h.1)
  obtain ⟨d,hd⟩ := h.2 x y hx hy
  obtain ⟨s,hs,hs'⟩ := ha.lift d 0
  refine ⟨x - D.w • s, algebraMap ℚ_[p] D.R (gammaLog p) • (y - f.disc.h1 s), ?_, ?_, ?_, ?_⟩
  · rw [map_sub,hx,LinearMap.map_smulₛₗ]
    change _ - D.bot D.w • _ = _
    rw [D.bot_w, zero_smul, sub_zero]
  · rw [map_sub,hx',LinearMap.map_smulₛₗ,hs',smul_zero,sub_zero]
  · rw [LinearMap.map_smulₛₗ,map_sub,f.low,hs,hd,sub_sub_cancel]
    change D.bot _ • _ = _
    rw [AlgHomClass.commutes,smul_smul,← map_mul,mul_inv_cancel₀ (gammaLog_ne p),map_one,one_smul]
  · rw [map_sub,hy,map_smul,← smul_sub,mul_smul,
      smul_smul ((algebraMap _ D.R) (gammaLog p)⁻¹),← map_mul,
      inv_mul_cancel₀ (gammaLog_ne p),map_one,one_smul]

/-- Constructor with specialization maps made syntactically independent. -/
lemma sounds_zero (A B : Tray D)
    (f : Trio.Hom A.disc B.disc) (g : Trio.Hom A.bot B.bot)
    {k : ℤ} (a : A.bot.H1) (z : B.bot.H1)
    (r : Trio.Map D.bot.toRingHom A.disc A.bot) (s : Trio.Map D.bot.toRingHom B.disc B.bot)
    (hk : k = 0) (hr : r = A.low) (hs : s = B.low)
    (hg : g.h1 a = 0)
    (h : ∀ x y, r.h1 x = a → f.h1 x = D.w • y →
      s.h1 y - algebraMap ℚ_[p] K (gammaLog p)⁻¹ • z ∈ LinearMap.range g.h1) :
    Sounds A B f g k a z := by
  subst r s
  rw [Sounds, _root_.ite_eq_left hk]
  exact ⟨hg,h⟩

lemma gap_fee (l : Lamp p) (n : ℕ) (w : ι → ℤ)
    (hw : ∀ i, 0 ≤ w i) (hn : 1 ≤ n)
    (A B : Tray l.D) (ha : A.Ready) (hb : B.Ready)
    (f : Trio.Hom A.disc B.disc) (g : Trio.Hom A.bot B.bot) (h : Trio.Hom A.top B.top)
    (lo : B.low.comp (υ := l.D.bot.toRingHom) f = g.comp A.low)
    (hi : B.high.comp (υ := l.D.top.toRingHom) f = h.comp A.high)
    (har : Trio.Arrow f (shiftFees (p := p) n w l.D.w))
    (a : Basis ι l.K A.bot.H1) (z : Basis ι l.K B.bot.H1)
    (a' : Basis ι l.K A.top.H1) (z' : Basis ι l.K B.top.H1)
    (hs : ∀ i, Sounds A B f g (w i) (a i) (z i))
    (hy : ∀ i, h.h1 (a' i) = z' i) :
    B.gap z z' = A.gap a a' + toll p n w -
      n * Fintype.card ι * pitch p (ell p l.b) := by
  let F := mkHom A B f g h lo hi
  obtain ⟨j₀,e,hj,h₀,h₁⟩ := l.fee_product n w hw hn
  choose u v hu hu' hv hd using fun i =>
    lift_resonant ha hb F (w i) (a i) (z i) (hs i) (a' i)
  rw [← h₀,← h₁]
  exact gap_divided ha hb u v _ hu hu' hv hd hy (fun _ => l.D.resonator_top _)
    (F.owes har (l.fees_w n w)) e hj

end Tray

/-! The other, horizontal divisor input to the Tone calculation: Euler factors. -/

namespace Tone

open _root_.CategoryTheory CategoryTheory

variable (V) [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma dual_twist_act (n : ℤ) (g : Gp p) (x : Dual ℚ_[p] V) :
    ((V.tateTwist p n).tateDual p).ρ g x =
    ((V.tateDual p).tateTwist p (-n)).ρ g x := by
  have h : tateChar ℚ_[p] p ℚ_[p] n (g⁻¹) = tateChar ℚ_[p] p ℚ_[p] (-n) g := by
    simp [tateChar_apply]
  refine LinearMap.ext fun v => ?_
  change tateChar ℚ_[p] p ℚ_[p] 1 g *
      x (tateChar ℚ_[p] p ℚ_[p] n (g⁻¹) • V.ρ g⁻¹ v) =
    tateChar ℚ_[p] p ℚ_[p] (-n) g •
      (tateChar ℚ_[p] p ℚ_[p] 1 g * x (V.ρ g⁻¹ v))
  rw [h,map_smul,mul_smul_comm]

def dualTwist (n : ℤ) :
    (V.tateTwist p n).tateDual p ≅ (V.tateDual p).tateTwist p (-n) where
  hom := ⟨LinearMap.id, dual_twist_act V n, continuous_id⟩
  inv := ⟨LinearMap.id, fun g x => (dual_twist_act V n g x).symm, continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl


private lemma det_twist {R M N : Type} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) (e : M ≃ₗ[R] N) (a : R) (ha : a ≠ 0) (n : ℤ)
    (h : ∀ x, g (e x) = a ^ (-n) • e (f x)) :
    LinearMap.det (1 - a ^ n • g) = LinearMap.det (1 - (1 : R) • f) := by
  rw [one_smul]
  refine Eq.trans ?_ (LinearMap.det_conj _ e)
  refine congrArg _ (LinearMap.ext fun y => ?_)
  obtain ⟨x,rfl⟩ := e.surjective y
  change e x - a ^ n • g (e x) = e (e.symm (e x) - f (e.symm (e x)))
  rw [e.symm_apply_apply,map_sub,h,smul_smul,zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero n ha),one_smul]

lemma eval_twist (n : ℤ) :
    (euler (V.tateTwist p n)).eval ((p.val : ℚ_[p]) ^ n) =
      (euler V).eval 1 :=
  (eval_euler ..).trans <| Eq.trans
    (det_twist (Cris.phi _ _) (Cris.phi _ _) ((Cris.twist (base p) V n).restrictScalars _)
      (p : ℚ_[p]) (by exact_mod_cast p.2.ne_zero) n (Cris.phi_twist (base p) V n))
    (eval_euler ..).symm

lemma twist_regular (n : ℕ) (hr : Regular V 1) :
    ClearAt (V.tateTwist p n) ((p.val : K) ^ n) ∧
    deltaAt (V.tateTwist p n) ((p.val : K) ^ n) = delta V 1 := by
  have h := eval_twist V n
  have g := eval_twist (V.tateDual p) (-(n : ℤ))
  rw [zpow_natCast] at h
  rw [← euler_iso (dualTwist V n),zpow_neg,zpow_natCast] at g
  rw [show (p.val : K) ^ n = algebraMap ℚ_[p] K ((p.val : ℚ_[p]) ^ n) by simp]
  constructor
  · apply ClearAt.at
    refine ⟨pow_ne_zero _ (by exact_mod_cast p.2.ne_zero), regularAt_base.mpr ?_⟩
    unfold Regular at *
    rw [h,g]
    rwa [inv_one] at hr
  · rw [deltaAt_map,delta,delta,h,g,inv_one]

end Tone

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
