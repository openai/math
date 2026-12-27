module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Wall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameRoot

/-!
# Thickness q obstruction to equivariant Kummer roots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField

variable {q : Nat.Primes} {m : ℕ}

namespace Shape

variable (s : Shape q)

def Quiet (T : s.W →+* s.W) : Prop :=
  ∀ b x, ‖s.face b x‖ = 1 → Red (s.face b (T x / x)) 1

end Shape

namespace Mazur

private lemma generator {τ : Gq q} (ht : IsTameGen τ) (hm : ¬q.val ∣ m) :
    ∃ π : Cp q, π ^ m = q.val ∧ IsPrimitiveRoot ((τ • π) / π) m := by
  obtain ⟨π,e⟩ := IsAlgClosed.exists_pow_nat_eq (q.val : AlgebraicClosure ℚ_[q]) (cop_pos hm)
  refine ⟨algebraMap _ _ π, by rw [← map_pow,e,map_natCast],?_⟩
  rw [Hodge.Cp.smul_algebraMap,← map_div₀]
  exact (ht.root hm e).map_of_injective (algebraMap (PadicAlgCl q) (Cp q)).injective

def ratio {K : Type} [Field K] (T : K →+* K) : K →*₀ K where
  toFun x := T x / x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [map_mul,mul_div_mul_comm]

variable {t : Thickness q} {T : t.W →+* t.W}

def Low (b : Bool) (x : t.W) := Red (t.face b x) 1

namespace Low

variable {b : Bool} {x y : t.W}

lemma one : Low (t := t) b 1 := by rw [Low,map_one]; exact Red.one

lemma mul (h : Low b x) (g : Low b y) : Low b (x*y) := by
  rw [Low,map_mul,← mul_one (1 : Crest q)]
  exact Red.mul h g

lemma div (h : Low b x) (g : Low b y) : Low b (x/y) := by
  rw [Low,map_div₀,← div_one (1 : Crest q)]
  exact Red.div h g one_ne_zero

lemma ne (h : Low b x) : x ≠ 0 := (map_ne_zero _).mp (Red.ne h one_ne_zero)

lemma cancel (h : Low b (x*y)) (g : Low b y) : Low b x :=
  mul_div_cancel_right₀ x g.ne ▸ h.div g

lemma zpow (h : Low b x) (n : ℤ) : Low b (x^n) := by
  rw [Low,map_zpow₀,← one_zpow n]
  exact Red.zpow h one_ne_zero _

lemma unique (hm : ¬q.val ∣ m) (h : Low b x) (g : Low b y)
    (e : x^m = y^m) : x = y := by
  have := Res.charP q (ProbeField q)
  exact (t.face b).injective (Red.root_unique h g one_ne_zero
    (by rwa [Ne,CharP.cast_eq_zero_iff _ q.val]) (by rw [← map_pow,e,map_pow]))

end Low

lemma u_ratio (eq : t.c = q.val) (h : (Shape.ann t).Quiet T) (b) :
    Low b (ratio T t.u) := by
  cases b
  · exact h _ _ t.u_norm
  · apply Low.cancel _ (show Low true (ratio T t.v) from h _ _ t.v_norm)
    rw [← map_mul]
    have g : ratio T (t.u*t.v) = 1 :=
      (div_eq_one_iff_eq t.uv_ne).mpr (by rw [t.uv,eq,map_natCast,map_natCast])
    rw [g]; exact Low.one

private lemma powers {K : Type} [Field K] (x : K) (i : ℤ) (m : ℕ) :
    (x^i)^m = (x^m)^i := by
  rw [← zpow_natCast, ← zpow_natCast x,← zpow_mul,← zpow_mul,mul_comm]


lemma low_both
    (hm : ¬q.val ∣ m) (eq : t.c = q.val) (h : (Shape.ann t).Quiet T)
    (y : t.W) (i : ℤ) (r : t.W)
    (hy : ‖t.face false y‖ = 1)
    (e : ratio T (y^m * t.u^i) = r^m)
    (hr : ∀ b, Low b r) :
    Low true (ratio T y) := by
  obtain ⟨d,w,wd⟩ := t.root_ratio hm T (u_ratio eq h)
  have hd (b) : Low b (d^i) := Low.zpow (wd b) _
  have wu : ratio T t.u = d^m := (div_eq_iff t.u_ne).mpr w
  have l : Low false (ratio T y) := h _ _ hy
  have a : ratio T y * d^i = r := Low.unique hm (l.mul (hd _)) (hr _) (by
    rw [mul_pow,← e,map_mul,map_pow,map_zpow₀,wu,powers])
  exact Low.cancel (a.symm ▸ hr true) (hd true)

lemma obstruction
    (hm : ¬q.val ∣ m) (eq : t.c = q.val) (h : (Shape.ann t).Quiet T)
    {τ : Gq q} (ht : IsTameGen τ) (cp : ∀ a : Cp q,
      T (algebraMap _ _ a) = algebraMap _ _ (τ • a))
    (y : t.W) (i : ℤ) (r : t.W)
    (norm : ∀ b, ‖t.face b (y^m * t.u^i)‖ = 1)
    (e : ratio T (y^m * t.u^i) = r^m)
    (hr : ∀ b, Low b r) : (m : ℤ) ∣ i := by
  have one {x : ProbeField q} (hx : ‖x‖^m = 1) : ‖x‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one (cop_pos hm).ne').mp (by simpa)
  simp only [map_mul,map_pow,map_zpow₀,norm_mul,norm_pow,norm_zpow] at norm
  have ly := low_both hm eq h y i r (one (by simpa [t.u_norm] using norm false)) e hr
  obtain ⟨π,w,w0⟩ := generator ht hm
  let a := algebraMap _ t.W π
  have n : ‖t.face true (a^i * y)‖ = 1 := one (by
    simp only [a,map_mul,map_zpow₀,AlgHom.commutes,norm_mul,norm_zpow,norm_algebraMap']
    rw [mul_comm,mul_pow,powers,← norm_pow π,w,← eq,← t.u_norm',norm])
  have prim : IsPrimitiveRoot (ratio T a) m := by
    change IsPrimitiveRoot (T _ / _) _
    rw [cp,← map_div₀]
    exact w0.map_of_injective (algebraMap (Cp q) t.W).injective
  have l : Low true (ratio T (a^i * y)) := h _ _ n
  rw [map_mul,map_zpow₀] at l
  apply (prim.zpow_eq_one_iff_dvd i).mp
  exact Low.unique hm (Low.cancel l ly) Low.one (by
    rw [powers,prim.pow_eq_one,one_zpow,one_pow])

lemma ann
    (hm : ¬q.val ∣ m) (eq : t.c = q.val) (h : (Shape.ann t).Quiet T)
    {τ : Gq q} (ht : IsTameGen τ) (cp : ∀ a : Cp q,
      T (algebraMap _ _ a) = algebraMap _ _ (τ • a))
    {χ : Kum m t.W} (hc : χ.Clean ℂ)
    {x r : t.W} (hx : χ.Rep x)
    (norm : ∀ b, ‖t.face b x‖ = 1)
    (e : T x = r^m * x)
    (hr : ∀ b, Low b r) : χ = 0 := by
  obtain ⟨i,hi⟩ := t.clean_power hm hc
  obtain ⟨y,rfl⟩ := (hx.eq_iff hi).mp rfl
  exact t.trivial_power hi (obstruction hm eq h ht cp y i r norm
    ((div_eq_iff hx.ne).mpr e) hr)

lemma wall
    {s : Shape q} {T : s.W →+* s.W}
    (hm : ¬q.val ∣ m) (thin : s = .disk ∨ s = .ann (.prime q))
    (h : s.Quiet T)
    {τ : Gq q} (ht : IsTameGen τ) (cp : ∀ a : Cp q,
      T (algebraMap _ _ a) = algebraMap _ _ (τ • a))
    {χ : Kum m s.W} (hc : χ.Clean ℂ)
    {x r : s.W} (hx : χ.Rep x)
    (norm : ∀ b, ‖s.face b x‖ = 1)
    (e : T x = r^m * x)
    (hr : ∀ b, Red (s.face b r) 1) : χ = 0 := by
  rcases thin with rfl|rfl
  · exact Shape.disk_zero hm hc rfl
  · exact ann hm (Thickness.prime_c q) h ht cp hc hx norm e hr

end Mazur
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
