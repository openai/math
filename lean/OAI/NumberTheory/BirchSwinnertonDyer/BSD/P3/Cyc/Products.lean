module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Sampling

/-!
# Equations from a sample

The power-coordinate product in a test ring, functoriality and behavior
in characteristic p under layer refinement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge WeilGroup

variable {p : Nat.Primes} {R S : Type*} [CommRing R] [CommRing S]

/-- A pair of maps from A_inf agreeing on the Witt constants. -/
@[ext] structure Axes (p : Nat.Primes) (R : Type*) [CommRing R] where
  x : AInf p →+* R
  y : AInf p →+* R
  agree : ∀ a : Wk0 p, x (algebraMap _ _ a) = y (algebraMap _ _ a)

section
variable (D : Axes p R)

def Axes.map (f : R →+* S) : Axes p S :=
  ⟨f.comp D.x, f.comp D.y, fun a => congrArg f (D.agree a)⟩

def Axes.turn (g : WeilGroup p) : Axes p R :=
  ⟨D.x, D.y.comp g.hat.toRingHom, fun a => by simp [D.agree a,hat_wk0]⟩

/-- The p^(−n) mesh map on TiltInt. -/
def root (n : ℤ) : TiltInt p ≃+* TiltInt p := TiltInt.phi ^ (-n)

lemma hat_root (g : WeilGroup p) (n) (z) :
    g.hatTilt (root n z) = root n (g.hatTilt z) :=
  ringAut_intertwine _ _ _ (fun _ => map_pow _ _ _) _ _

lemma root_next (n) (z : TiltInt p) : root (n+1) z ^ (p:ℕ) = root n z := by
  rw [← TiltInt.phi_apply, root, ← ringAut_succ, show -(n+1)+1 = -n by omega]
  rfl

lemma root_add (n) (k : ℕ) (z : TiltInt p) :
    root (n+k) z ^ ((p:ℕ)^k) = root n z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, pow_succ', pow_mul, root_next, ih]

section Reduce

variable (f : AInf p →+* R) (hp : (p:R) = 0)

@[no_expose] def modp (hp : (p:R) = 0) : TiltInt p →+* R :=
  AInf.red.liftOfSurjective (AInf.red_surjective p) ⟨f, fun a ha => by
    have h := map_dvd f ((AInf.red_eq_zero a).mp ha)
    rwa [map_natCast,hp,zero_dvd_iff] at h⟩

lemma modp_red (x) : modp f hp (AInf.red x) = f x := by
  rw [modp,RingHom.liftOfSurjective_comp_apply]

lemma modp_apply (x) : modp f hp x = f (AInf.teich x) := by
  simpa using modp_red f hp (AInf.teich x)

lemma modp_pFlat : modp f hp (pFlat p) = f (AInf.z p) := modp_apply ..

lemma Axes.agree_modp (a : k0 p) :
    modp D.x hp (algebraMap _ _ a) = modp D.y hp (algebraMap _ _ a) := by
  simp [modp_apply,AInf.teich_wk0,D.agree]

lemma modp_kills : Kills (modp f hp) ↔ IsNilpotent (f (AInf.z p)) := by
  rw [← modp_pFlat f hp]
  exact ⟨fun h => h.nil (by rw [v_pFlat]; exact zero_lt_one),
    Kills.of_nil (ne_zero_of_v (r := 1) v_pFlat)⟩

end Reduce
end

namespace Chart
variable (A : Chart p) (D : Axes p R)

/-- Tilt input of sample. The shifted chart uses 1+t. -/
def input (sh : Bool) (n : ℤ) : TiltInt p :=
  if sh then 1 + root n A.t else root n A.t

def factor (sh : Bool) (n : ℤ) (g : WeilGroup p) :=
  D.y (AInf.teich (A.input sh n)) - D.x (AInf.teich (g.hatTilt (A.input sh n)))

def product (sh : Bool) (s : Sample p) := mp s.labels (A.factor D sh s.n)

lemma v_root (n) : v (root n A.t) = ↑(A.beta n) :=
  v_phi A.v_t _

lemma v_hat_root (g : WeilGroup p) (n) :
    v (g.hatTilt (root n A.t)) = ↑(A.beta n * scale p g.deg) :=
  g.v_hatTilt (A.v_root n)

variable (sh : Bool)

lemma map_factor (f : R →+* S) (n g) :
    f (A.factor D sh n g) = A.factor (D.map f) sh n g := map_sub ..

lemma map_product (f : R →+* S) (s) :
    f (A.product D sh s) = A.product (D.map f) sh s := by
  simp [product,map_mp,map_factor]

lemma product_restrict (s : Sample p) (V : TopologicalSpace.Clopens (WeilGroup p)) :
    A.product D sh (s.restrict V) * A.product D sh (s.restrict Vᶜ) = A.product D sh s := by
  simpa [product,Sample.restrict] using congrArg (fun t => mp t (A.factor D sh s.n)) (s.restrict_add_compl V)

lemma product_sum {ι : Type*} [Fintype ι] {s : Sample p} {t : ι → Multiset (WeilGroup p)}
    (ht : ∑ i, t i = s.labels) :
    A.product D sh s = ∏ i, A.product D sh ⟨s.n,t i⟩ := by
  rw [product, ← ht, mp_sum]
  rfl

lemma translate_input (k : WeilGroup p) (n) :
    (A.translate k).input sh (n+k.deg) = k.hatTilt (A.input sh n) := by
  have h : root (n+k.deg) (A.translate k).t = k.hatTilt (root n A.t) := by
    rw [translate_t, hat_root, hatTilt_apply, phi_smul, root, neg_add, zpow_add]
    rfl
  cases sh <;> simp [input,h,-translate_t]

lemma translate_factor (k : WeilGroup p) (n g) :
    (A.translate k⁻¹).factor D sh (n + -k.deg) (g*k) =
      A.factor (D.turn k⁻¹) sh n g := by
  rw [factor, ← deg_inv, translate_input, ← RingAut.mul_apply, ← hatTilt_mul, mul_inv_cancel_right,
    ← hat_teich]
  rfl

lemma translate_product (k : WeilGroup p) (s : Sample p) :
    (A.translate k⁻¹).product D sh (s.align k) =
      A.product (D.turn k⁻¹) sh s := by
  simp [Sample.align,product,mp_map,translate_factor]

variable (hp : (p:R) = 0)

lemma factor_eq (n g) :
    A.factor D sh n g = modp D.y hp (root n A.t) -
      modp D.x hp (g.hatTilt (root n A.t)) := by
  rw [factor,← modp_apply _ hp, ← modp_apply D.x hp]
  cases sh <;> simp [input]

include hp

lemma factor_raise (n) (k : ℕ) (g) :
    A.factor D sh (n+k) g ^ ((p:ℕ)^k) = A.factor D sh n g := by
  nontriviality R
  have := (CharP.charP_iff_prime_eq_zero p.2).mpr hp
  rw [A.factor_eq _ _ hp, sub_pow_char_pow, ← map_pow, ← map_pow (modp D.x hp),
    ← map_pow g.hatTilt, root_add, A.factor_eq _ _ hp]

lemma raise (s : Sample p) {m : ℤ} (hm : s.n ≤ m) :
    ∃ t : Sample p, t.n = m ∧ t.labels ⊆ s.labels ∧
      A.product D sh t = A.product D sh s ∧ A.emp t = A.emp s := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = s.n + k := ⟨(m-s.n).toNat, by omega⟩
  refine ⟨⟨_, ((p:ℕ)^k) • s.labels⟩, rfl, ?_, ?_, ?_⟩
  · intro g hg
    exact (Multiset.mem_nsmul.mp hg).2
  · simp [product,mp_nsmul,← mp_pow,A.factor_raise _ _ hp]
  · ext f
    simp only [emp,ms_nsmul,nsmul_eq_mul,Nat.cast_pow,beta,scale_add]
    simp only [scale,zpow_neg,
      zpow_natCast]
    have hn := (zero_lt_one.trans (p_gt p)).ne'
    field_simp

variable (hx : IsNilpotent (D.x (AInf.z p)))
include hx

variable (hy : IsNilpotent (D.y (AInf.z p)))
include hy

/-- A factor also divides differences on the whole layer. -/
lemma factor_dvd {z : TiltInt p} (hz : z ∈ layer A.S) (n g) :
    A.factor D sh n g ∣ modp D.y hp (root n z) - modp D.x hp (g.hatTilt (root n z)) := by
  rw [A.factor_eq _ _ hp]
  refine A.delta_dvd (((modp_kills D.y hp).mpr hy).pre_equiv (root n))
    ((((modp_kills D.x hp).mpr hx).pre_equiv g.hatTilt).pre_equiv (root n)) ?_ hz
  intro a
  simp [root, -zpow_neg, TiltInt.phi_zpow_k0, hatTilt_k0, D.agree_modp hp]

variable {A} {B : Chart p}

lemma factor_refine (e : A ≤ B) (U : Reps A.H B.H) (sh' : Bool) (n g) :
    Associated (A.factor D sh n g) (∏ i, B.factor D sh' n (g * U.elt i)) := by
  rw [A.factor_eq _ _ hp]
  have h := split e U (((modp_kills D.y hp).mpr hy).pre_equiv (root n))
    ((((modp_kills D.x hp).mpr hx).pre_equiv g.hatTilt).pre_equiv (root n))
    (by simp [root, -zpow_neg, TiltInt.phi_zpow_k0, hatTilt_k0, D.agree_modp hp])
  convert! h using 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [B.factor_eq _ _ hp, hatTilt_mul,RingAut.mul_apply,hat_root (U.elt i),
    hatTilt_inertia _ (U.mem i).1]
  rfl

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
