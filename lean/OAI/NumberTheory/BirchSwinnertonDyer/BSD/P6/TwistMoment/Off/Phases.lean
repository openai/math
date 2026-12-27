module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Normalized Gauss sums; support and phases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

variable {ℓ : ℤ} {j r c : ℕ+}

def G (ℓ : ℤ) (n : ℕ+) : ℂ :=
  cexp (ht n / 2) * tf n (zchi n) ℓ

theorem G_tab (ℓ : ℤ) (n : ℕ+) : Tab (G ℓ n) (0.5 * ht n) := by
  have u : Tab (tf n (zchi n) ℓ) 0 := tf_norm (tab_zchi n) _
  exact ((tab_exp _).mul u).mono (by simp; linarith)

theorem G_sf (ℓ : ℤ) (oc : Odd c.val) (sf : Squarefree c.val) :
    G ℓ c = phase c * chi c ℓ := by
  rw [G,gauss oc sf,zchi_cast,neg_div,Complex.exp_neg]
  field_simp

theorem G_crt (ℓ : ℤ) (rt : Odd r.val) (oc : Odd c.val) (cp : r.Coprime c) :
    G ℓ (r*c) = G ℓ r * G ℓ c * chi c (shade r) := by
  unfold G
  have w (x : ℤ) : zchi (r*c) x = zchi r x * zchi c x := by
    simp only [zchi_cast,mul_chi]
  rw [tf_crt rfl cp _ _ _ w]
  simp only [map_mul,tf_const_mul,zchi_nat]
  rw [chi_shade_mul rt oc cp,ht_mul,Complex.ofReal_add,add_div,Complex.exp_add]
  ring

/-! ## Zero frequency -/

private theorem principal {m : ℕ+} {f : ZMod m → ℂ}
    (u : ∀ x, IsUnit x → f x = 1) (v : ∀ x, ¬ IsUnit x → f x = 0) :
    tf m f 0 = m.val.totient / (m : ℂ) := by
  rw [tf_zero, ← ZMod.card_units_eq_totient,
    show ∑ x, f x = ∑ _x : (ZMod m)ˣ, (1 : ℂ) from ?_]
  · simp
  exact (hasSum_fintype f).unique (listVia (hasSum_fintype _)
    _ Units.val_injective (fun x ne => by
      have h : IsUnit x := by_contra (fun hx => ne (v _ hx))
      exact h)
    (fun x => u _ x.isUnit))

theorem G_sq (m : ℕ+) : G 0 (m^2) = m.val.totient := by
  have e : cexp (ht (m^2)/2) = m := by
    rw [← cexp_ht,ht_pow]
    congr 1; push_cast; ring
  let f (x : ZMod m) := zchi m x * zchi m x
  have lift (x : ℤ) : zchi (m^2) x = f x := by
    simp only [f,zchi_cast,sq,mul_chi]
  rw [G,e,tf_lift (sq m).symm f _ lift, Int.cast_zero,
    ← show stride (sq m).symm 0 = 0 from by simpa only [Int.cast_zero,mul_zero] using stride_int (sq m).symm 0,
    stretch_stride, principal (fun _ h => zchi_sq_one h) ?_,
    mul_div_cancel₀ _ (by simp)]
  intro x hx
  simp [MulChar.map_nonunit _ hx]

private theorem trivial {n : ℕ+} (hne : G 0 n ≠ 0)
    (x : ZMod n) (hx : IsUnit x) : zchi n x = 1 := by
  rw [G, Int.cast_zero, mul_ne_zero_iff] at hne
  apply mul_right_cancel₀ hne.2
  rw [← tf_zchi_unit hx, mul_zero, one_mul]

private theorem trivial_base {u d : ℕ+} (hne : G 0 (u^2*d) ≠ 0)
    (x : ZMod d) (hx : IsUnit x) : zchi d x = 1 := by
  obtain ⟨y,rfl⟩ := hx
  have dv : d ∣ u^2*d := dvd_mul_left ..
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective (PNat.dvd_iff.mp dv) y
  change zchi d (red dv v) = 1
  let b := liftPos (v : ZMod (u^2*d : ℕ+))
  have cp : b.Coprime u := cp_sq₂.mp (cp_mul₂.mp (liftPos_cp v.isUnit)).1
  have e : (b : ZMod (u^2*d : ℕ+)) = v := liftPos_cast _
  rw [← trivial hne _ v.isUnit, ← e, map_natCast, zchi_nat,zchi_nat,sq_mul_chi cp]

theorem G_zero {n : ℕ+} (on : Odd n.val) (hne : G 0 n ≠ 0) :
    ∃ m, m^2 = n := by
  obtain ⟨m,D,rfl⟩ := core_exists n
  have od := odd_down (dvd_mul_left ..) on
  have h : G 0 D.val ≠ 0 := by
    rw [G,Int.cast_zero,principal (trivial_base hne) (fun _ h => MulChar.map_nonunit _ h)]
    have pos := Nat.totient_pos.mpr D.val.pos
    exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (by simp))
  rw [G_sf _ od D.property,mul_ne_zero_iff] at h
  have e := h.2
  simp [chi,jacobiSym.eq_zero_iff] at e
  exact ⟨m, by rw [e, mul_one]⟩

/-! ## Other frequencies -/

private lemma pow_chi (p : ℕ+) (x : ℤ) (k : ℕ) : chi (p^k) x = (chi p x)^k := by
  induction k with
  | zero => simp [one_chi]
  | succ k h => rw [pow_succ, mul_chi, h, pow_succ]

/-- If p^(k+1)|r then p^k divides any frequency where G is nonzero.
Factor the symbol modulo r/p^k. -/
lemma drop (hℓ : ℓ = j ∨ ℓ = -j)
    {p : ℕ+} {k : ℕ} (h : p^(k+1) ∣ r) (hne : G ℓ r ≠ 0) : p^k ∣ j := by
  obtain ⟨d,rfl⟩ := h
  have w : p^k * (p*d) = p^(k+1)*d := by rw [pow_succ,mul_assoc]
  let v (x : ZMod (p*d : ℕ+)) :=
    (zchi p (red (dvd_mul_right ..) x))^(k+1) * zchi d (red (dvd_mul_left ..) x)
  have lift (x : ℤ) : zchi (p^(k+1)*d) x = v x := by
    simp only [v,map_intCast,zchi_cast,mul_chi,pow_chi]
  rw [G,tf_lift w v _ lift] at hne
  have : ((p^k : ℕ+) : ℤ) ∣ ℓ := (stride_mem w ℓ).mp
    (by_contra (fun h => hne (by rw [stretch_away _ _ h,mul_zero])))
  have : ((p^k : ℕ+) : ℤ) ∣ j := by rcases hℓ with rfl|rfl <;> simpa
  exact PNat.dvd_iff.mpr (Int.natCast_dvd_natCast.mp this)

lemma G_hard (hℓ : ℓ = j ∨ ℓ = -j) (cp : c.Coprime j) (hne : G ℓ c ≠ 0) :
    Squarefree c.val := by
  obtain ⟨u,D,rfl⟩ := core_exists c
  have du : u ∣ j := by
    simpa using drop (k:=1) hℓ (dvd_mul_right ..) hne
  have hu := (soft_dvd du).eq_one (cp.coprime_dvd_left (dv₂ rfl))
  rw [hu, one_pow, one_mul]
  exact D.property

lemma G_soft (hℓ : ℓ = j ∨ ℓ = -j) (s : Soft j r) (hne : G ℓ r ≠ 0) :
    r ∣ j^2 := by
  obtain ⟨n,ns⟩ := s
  refine dvd_via_mult.mpr fun p => ?_
  by_cases hp : p.Prime
  · let q : ℕ+ := ⟨p,hp.pos⟩
    rcases h : r.val.factorization p with _|k
    · exact Nat.zero_le _
    have dv : q^(k+1) ∣ r := PNat.dvd_iff.mpr ((hp.pow_dvd_iff_le_factorization
      r.pos.ne').mpr h.ge)
    have low : k ≤ j.val.factorization p := (hp.pow_dvd_iff_le_factorization
      j.pos.ne').mp (PNat.dvd_iff.mp (drop hℓ dv hne))
    have b := dvd_via_mult.mp ns p
    rw [h] at b
    simp [Nat.factorization_pow] at b ⊢
    by_cases e : j.val.factorization p = 0
    · simp [e] at b
    · omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def sign (w : Bool) : ℤ := if w then -1 else 1

lemma sign_pm (w : Bool) : sign w = 1 ∨ sign w = -1 := by cases w <;> simp [sign]

/-- Fourier coefficients for the combined mod-4 phase. -/
def amp (r : ℕ+) (w : Bool) : ℂ :=
  (1 + (if shade r = 1 then 1 else -1) * sign w * Complex.I) / 2

lemma amp_tab (r w) : Tab (amp r w) 0 := by
  apply tab_unit
  rw [amp, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  apply (norm_add_le ..).trans
  rcases sign_pm w with h|h <;> split <;> norm_num [h]

lemma rotate (ro : Odd r.val) (co : Odd c.val) :
    phase c * chi c (shade r) = ∑ w, amp r w * chi c (sign w) := by
  rw [Fintype.sum_bool]
  rcases shade_pm ro with R|R <;> rcases shade_pm co with C|C <;>
    simp [sign,amp,R,C,phase,chi_one,chi_neg_one co] <;> ring

/-! ## Additive phase and its character expansion -/

variable (s : Setup)

def point (a n : ℕ+) : ZMod s.M0 :=
  ((a : ZMod s.M0)^2 * n)⁻¹ * s.κ

def spark (a : ℕ+) (ℓ : ℤ) (n : ℕ+) :=
  eMod s.M0 (ℓ * point s a n)

lemma expand (a : ℕ+) (ℓ : ℤ) :
    ∃ b : DirichletCharacter ℂ s.M0 → ℂ, (∀ ψ, Tab (b ψ) 0) ∧
      ∀ n : ℕ+, n.Coprime s.M0 → spark s a ℓ n = ∑ ψ, b ψ * ψ n := by
  let F (u : (ZMod s.M0)ˣ) :=
    eMod s.M0 (ℓ * (((a : ZMod s.M0)^2 * u)⁻¹ * s.κ))
  have pos := Nat.totient_pos.mpr s.M0.pos
  refine ⟨fun ψ => (∑ u, F u * ψ ((u : ZMod s.M0)⁻¹)) / s.M0.val.totient,
    fun ψ => ?_, fun n hn => ?_⟩
  · rw [Tab,Real.exp_zero,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr pos)]
    refine le_trans (norm_sum_le_of_le _ (n := fun _ => 1) (fun u _ => ?_)) ?_
    · rw [norm_mul]
      simp [F]
    · simp [ZMod.card_units_eq_totient]
  · simp_rw [div_mul_eq_mul_div,Finset.sum_mul,mul_assoc,← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
    obtain ⟨u,e⟩ := cp_unit.mp hn
    rw [Finset.sum_eq_single u, _root_.ite_eq_left e,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
    · simp [spark,point,F,e]
    · intro v _ h
      rw [_root_.ite_eq_right (fun t => h (Units.ext (t.trans e.symm))),mul_zero]
    · simp

/-! ## Characters of the c series -/

def ξ (ℓ : ℤ) (ψ : DirichletCharacter ℂ s.M0) (w : Bool) (c : ℕ+) :=
  ψ c * chi c (sign w * s.κ * s.M0 * ℓ)

lemma ξ_tab (ℓ ψ w c) : Tab (ξ s ℓ ψ w c) 0 :=
  ((tab_unit (ψ.norm_le_one _)).mul (tab_chi ..)).mono (by simp)

lemma ξ_one (ℓ ψ w) : ξ s ℓ ψ w 1 = 1 := by simp [ξ,one_chi]

lemma ξ_mul (ℓ ψ w c d) : ξ s ℓ ψ w (c*d) = ξ s ℓ ψ w c * ξ s ℓ ψ w d := by
  simp only [ξ, PNat.mul_coe, Nat.cast_mul, map_mul, mul_chi]
  ring

private lemma fixed_twist {t : ℕ+} (ht : Soft s.M0 t) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ φ : DirichletCharacter ℂ s.M0,
      ∀ c : ℕ+, c.Coprime s.M0 → chi c (σ*t) = φ c := by
  let g (x : ZMod s.M0) := if IsUnit x then chi (liftPos x) (σ*t) else 0
  have gc (c : ℕ+) (hc : c.Coprime s.M0) : g c = chi c (σ*t) := by
    have co := cp_odd s.eight hc
    have u := cp_unit.mp hc
    have lo := cp_odd s.eight (liftPos_cp u)
    rw [show g c = _ from _root_.ite_eq_left u, chi_mul, chi_mul, ht.chi_congr s.eight lo co (liftPos_cast _)]
    rcases hσ with rfl|rfl
    · rw [chi_one, chi_one]
    · rw [chi_neg_one lo, chi_neg_one co, shade_congr s.eight (liftPos_cast _)]
  refine ⟨{ toFun := g
            map_one' := ?_
            map_mul' := ?_
            map_nonunit' := fun _ e => _root_.ite_eq_right e }, fun c hc => (gc c hc).symm⟩
  · simpa [one_chi] using gc 1 (by simp)
  · intro x y
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have h := gc _ (cp_mul₁.mpr ⟨liftPos_cp hx, liftPos_cp hy⟩)
        rw [mul_chi, ← gc _ (liftPos_cp hx), ← gc _ (liftPos_cp hy)] at h
        simpa only [PNat.mul_coe,Nat.cast_mul,liftPos_cast] using h
      · simp [g,hy]
    · simp [g,hx]

private lemma pm {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- The character induces from q and the fixed modulus, q the squarefree part away
from M. Agreement on units modulo Mj is all we'll need. -/
lemma induced (hℓ : ℓ = j ∨ ℓ = -j) (ψ : DirichletCharacter ℂ s.M0) (w : Bool) :
    ∃ q : ℕ+, Squarefree q.val ∧ q.Coprime s.M0 ∧ q ∣ j ∧
      ∃ φ : DirichletCharacter ℂ s.M0, ∀ c : ℕ+, c.Coprime (s.M0*j) →
        ξ s ℓ ψ w c = chi q c * φ c := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℤ, (v = 1 ∨ v = -1) ∧ ℓ = v*j := by
    rcases hℓ with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  obtain ⟨u,⟨d,sf⟩,e⟩ := core_exists j
  obtain ⟨⟨⟨t,st⟩,⟨q,qm⟩⟩,e'⟩ := (soft_split s.M0).2 d
  change t*q = d at e'
  change j = u^2*d at e
  subst d j
  rw [PNat.mul_coe, Nat.squarefree_mul_iff] at sf
  have qo := cp_odd s.eight qm
  obtain ⟨φ,hφ⟩ := fixed_twist s ((soft_dvd dvd_rfl).mul st)
    (pm (pm (pm (sign_pm w) s.pm) hv) (shade_pm qo))
  refine ⟨q,sf.2.2,qm,(dvd_mul_left ..).trans (dvd_mul_left ..),ψ * φ,fun c cp => ?_⟩
  obtain ⟨cm,cj⟩ := cp_mul₂.mp cp
  have cu := cp_sq₂.mp (cp_mul₂.mp cj).1
  have sh : shade q * shade q = 1 := by rcases shade_pm qo with h|h <;> simp [h]
  rw [MulChar.mul_apply, ← hφ c cm, chi_rec qo (cp_odd s.eight cm), ξ]
  have e : sign w * s.κ * s.M0 * (v * ((u^2*(t*q) : ℕ+) : ℤ)) =
      (u * (u : ℤ)) * (shade q * q *
        (sign w * s.κ * v * shade q * ((s.M0 * t : ℕ+) : ℤ))) := by
    conv => lhs; rw [← one_mul (_ * (_ * _)), ← sh]
    push_cast
    ring
  rw [e,chi_mul,chi_mul,chi_sq_one cu.symm,one_mul,chi_mul,chi_mul]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Off
