module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeDamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Fourier decomposition of the flat source

Double-copy identity and its use in computing the numerators in
the electric-tide and pole measurements. Finally `read_tide` and
`read_spin` are the inputs for the damped spatial integrals in Damping.

ADS (The flat multiplier).

## Two-wave curvature identity

First we work out some algebra in arbitrary dimension. For transverse
traceless null-square plane waves, evaluate the negative mixed second
Ricci on the annihilator of the total momentum. Its form is suggestive
of a double copy, hence our naming; just contraction algebra is used.

* `second`: from dual-number jets to the ordinary second-variation
  formula (`piece` for each ordering).
* `partial_cost`: one piece contracted into two vectors, for two waves
  (`ray`). Here p,q are log-gradients; in the application those include
  the imaginary unit.
* `double_copy`: add both pieces; this gives a current square plus a
  term carrying an explicit inner product of gradients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove

section
namespace KLT
open Ext Ext.EE WAction.Raw Matrix
open scoped DualNumber

variable {ι R : Type} [Fintype ι]

section

variable [CommRing R] [Algebra ℚ R]

lemma first (s : State ι R) (h) :
    dT .ric s h =
      linRicci s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2 + (3 : R) • h.1 := by
  simp only [dT, T, WAction.Raw.tangent, duoJ, ricci_duo,
    show (3 : R[ε]) = duo 3 0 from rfl, duoM_smul, duoM_add, zero_smul, add_zero]
  rfl

def flat (g u : Matrix ι ι R) : State ι R :=
  ((g, 0, 0), u, 0)

/-- Ordered-pair term of mixed dΓ: metric jet a acts on inverse slot,
b on differentiated metric. -/
def shift (u : Matrix ι ι R) (a b : MJ ι R) (i : ι) :=
  christ (linInv u a.1) (b.2.2 i) + christ (linInv u (a.2.1 i)) b.2.1

def piece (u : Matrix ι ι R) (a b : MJ ι R) :=
  contract (curl (shift u a b) + wedge (christ u a.2.1) (christ u b.2.1))

section
variable (u : Matrix ι ι R) (a b : MJ ι R)

abbrev ua := duoM u (linInv u a.1)
abbrev up := duoJ 0 a
abbrev test := constJ b

lemma christ_zero_r (i j k) : christ u (fun _ => 0) i j k = 0 := by simp [christ]

lemma pick (s i j k) :
    (linDChrist (ua u a) (up a).2.1 (up a).2.2
      (test b).1 (test b).2.1 (test b).2.2 s i j k).snd =
      shift u a b s i j k + shift u b a s i j k := by
  simp only [linDChrist, linChrist, Pi.add_apply, ua, up, test, constJ, duoJ, shift, linRaise, linInv, raise,
    duoM_mul, duoM_add, duoM_neg, christ_duo_gen, duo_add, duo_snd,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, christ_zero_r]
  rw [add_assoc, add_add_add_comm]

lemma cut1 (i j k) :
    christ (ua u a) (up a).2.1 i j k = duo 0 (christ u a.2.1 i j k) := by
  simp only [ua, up, duoJ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, christ_duo_gen, christ_zero_r, add_zero]

lemma cut2 (i j k) :
    (linChrist (ua u a) (up a).2.1 (test b).1 (test b).2.1 i j k).fst =
      christ u b.2.1 i j k := by
  simp only [linChrist, Pi.add_apply, ua, up, test, constJ, duoJ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    linInv, raise, duoM_mul, duoM_neg, christ_duo_gen, duo_add, duo_fst, christ_zero_r, add_zero]

lemma second (g) :
    d2N (flat g u) a b = piece u a b + piece u b a := by
  rw [d2N, d2T, first]
  ext i j
  rw [map_apply, Matrix.add_apply]
  change (linRicci (ua u a) (up a).2.1 (up a).2.2
    (test b).1 (test b).2.1 (test b).2.2 i j + (3 : R[ε])*duo (b.1 i j) 0).snd = _
  rw [show (3 : R[ε]) = duo 3 0 from rfl, duo_mul, TrivSqZeroExt.snd_add, duo_snd,
    mul_zero, zero_mul, add_zero, add_zero]
  simp only [piece, linRicci, contract, linRiemannUp, curl, wedge, Pi.add_apply, of_apply, Matrix.add_apply,
    TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, pick,
    cut1, DualNumber.snd_mul, cut2, duo_fst, duo_snd, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by rw [add_sub_add_comm, add_right_comm, add_assoc, add_add_add_comm])

end
end

variable [Field R]

/-- Rank-one plane wave jet; p is log-gradient, b polarization. -/
def ray (p b : ι → R) : MJ ι R :=
  let w := of fun i j => 2 * (b i * b j)
  (w, fun i => p i • w, fun i j => (p i * p j) • w)

def pairU (u : Matrix ι ι R) (b c : ι → R) := b ⬝ᵥ (u *ᵥ c)

def slot (e : Matrix ι ι R) (X Y : ι → R) := X ⬝ᵥ (e *ᵥ Y)

lemma slot_add (e f : Matrix ι ι R) (X Y) :
    slot (e + f) X Y = slot e X Y + slot f X Y := by
  rw [slot, add_mulVec, dotProduct_add]; rfl

def halfCost (u : Matrix ι ι R) (p q b c X Y : ι → R) :=
  let d := pairU u b c
  let a := pairU u b q
  let v := pairU u c p
  (p ⬝ᵥ Y)*(q ⬝ᵥ X)*d^2 + 2*(b ⬝ᵥ Y)*(c ⬝ᵥ X)*(a*v - pairU u p q*d) +
    2*a*(((q ⬝ᵥ Y)*(c ⬝ᵥ X) + (q ⬝ᵥ X)*(c ⬝ᵥ Y))*d - (c ⬝ᵥ X)*(c ⬝ᵥ Y)*a)

section
open scoped TensorRing.Gen

variable [CharZero R] [Algebra ℚ R]

lemma partial_cost (u : Matrix ι ι R) (us : ∀ i j, u i j = u j i)
    (p q b c X Y : ι → R)
    (hb : pairU u b b = 0) (hp : pairU u b p = 0)
    (hy : q ⬝ᵥ Y = -(p ⬝ᵥ Y)) :
    -slot (piece u (ray p b) (ray q c)) X Y = halfCost u p q b c X Y := by
  simp only [pairU, mulVec, dotProduct, Finset.mul_sum] at hb hp hy
  simp only [slot, piece, ray, shift, curl, wedge, contract, christ, linInv, raise, halfCost,
    pairU, mulVec, dotProduct, of_apply, Pi.add_apply, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, EE.half, map_inv₀, map_ofNat]
  tensor_ring [us, hb, hp, hy]

def current (u : Matrix ι ι R) (p q b c X : ι → R) :=
  (p ⬝ᵥ X) * pairU u b c + pairU u b q * (c ⬝ᵥ X) - pairU u c p * (b ⬝ᵥ X)

omit [CharZero R] [Algebra ℚ R] in
lemma pairU_comm {u : Matrix ι ι R} (us : u.IsSymm) (p q : ι → R) :
    pairU u p q = pairU u q p := by
  rw [pairU, dotProduct_mulVec, ← mulVec_transpose, us.eq, dotProduct_comm]; rfl

theorem double_copy (g u : Matrix ι ι R) (us : u.IsSymm)
    (p q b c X Y : ι → R)
    (hb : pairU u b b = 0) (hp : pairU u b p = 0)
    (hc : pairU u c c = 0) (hq : pairU u c q = 0)
    (hx : q ⬝ᵥ X = -(p ⬝ᵥ X)) (hy : q ⬝ᵥ Y = -(p ⬝ᵥ Y)) :
    -slot (d2N (flat g u) (ray p b) (ray q c)) X Y =
      -2 * current u p q b c X * current u p q b c Y -
      2 * pairU u p q * pairU u b c * ((b ⬝ᵥ X)*(c ⬝ᵥ Y) + (c ⬝ᵥ X)*(b ⬝ᵥ Y)) := by
  rw [second, slot_add, neg_add, partial_cost u (fun i j => us.apply j i) _ _ _ _ _ _ hb hp hy,
    partial_cost u (fun i j => us.apply j i) _ _ _ _ _ _ hc hq (by rw [hy, neg_neg])]
  rw [halfCost, halfCost, current, current, hx, hy, pairU_comm us c b, pairU_comm us q p]
  ring

end

end KLT
end

section
open ZoomCalc Pack Screen Matrix Ext WAction
open scoped ComplexConjugate
open Collar (put tail V4 M4)

variable [Zoom]

/-! ## Plane wave source and algebra

For waves on a pair (s,e; b,f) of unit spinors and energies, consider
first just the circular polarizations. We take the jet amplitudes of
these modes (`beam`) with energies -e,f respectively; then
* `feed` them into the source.
* `probeL` evaluates the double curl of that source, against an
  electric test. `tidal_beam` identifies the result with the expected
  amplitude from Algebra.
* `spinL` is another contraction of the source. In this case we need
  the result only at f=e (`spin_beam`).

Then consider the helicity vectors: `source`, `probe_source`, `spin_source`.
-/

abbrev JetC := Raw.MJ (Fin 4) KC
abbrev Net := M4 KC

def mom (e : K) (s : KS3) : V4 K := put (-e) (e • spot s)
def wind (a : V4 K) : V4 KC := fun i => KC.I * a i
def grad4 (e : K) (s : KS3) := wind (mom e s)

def beam (e : K) (s : KS3) (b : W) : JetC :=
  KLT.ray (grad4 e s) (put 0 b)

/-- Negative mixed Ricci at flat metric, in argument order
`(negative wave, positive wave)` (i.e., reversed). -/
def feed : JetC →ₗ[KC] JetC →ₗ[KC] Net :=
  -(LinearMap.mk₂ KC (Raw.d2N (KLT.flat Hyp.η4 Hyp.η4))
    (fun _ _ _ => (Raw.d2T_linear1 ..).map_add _ _)
    (fun _ _ _ => (Raw.d2T_linear1 ..).map_smul _ _)
    (fun _ _ _ => (Raw.d2T_linear2 ..).map_add _ _)
    (fun _ _ _ => (Raw.d2T_linear2 ..).map_smul _ _)).flip

def leg (ω : K) (k : V) (a : Fin 3) : V4 KC :=
  put (k a) (Pi.single a (ω : KC))

def curlSlot (ω : K) (k : V) (H : Net) (i j : Fin 3) : KC :=
  KLT.slot H (leg ω k i) (leg ω k j)

def probeL (ω : K) (k : V) (D : Spectrum) : Net →ₗ[KC] KC where
  toFun H := ∑ i, ∑ j, (dab k D i j : KC) * curlSlot ω k H i j
  map_add' := by simp [curlSlot, KLT.slot_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c H
    simp only [curlSlot, KLT.slot, smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_left_comm _ c, RingHom.id_apply, Finset.mul_sum]

def spinL (v k : V) : Net →ₗ[KC] KC where
  toFun H := KC.I / K.pi * KLT.slot H (put 1 0) (put 0 (liftV (cross3 v k)))
  map_add' := by simp [KLT.slot_add, mul_add]
  map_smul' := by
    intro c H
    rw [KLT.slot, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm _ c]; rfl

section
variable (e f : K) (s b : KS3)

lemma grad4_eq :
    grad4 e s = put (-(KC.I * e)) ((KC.I * e) • liftV (spot s)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Collar.put_succ, grad4, wind, mom, mul_assoc, liftV]

lemma eta_pair (τ u : KC) (X Y : W) :
    KLT.pairU Hyp.η4 (put τ X) (put u Y) = -(τ*u) + X ⬝ᵥ Y := by
  have h : Hyp.η4 *ᵥ put u Y = put (-u) Y := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Collar.put_succ, Hyp.η4, mulVec_diagonal]
  rw [KLT.pairU, h, Collar.dot_put, mul_neg]

lemma liftV_sub (v w : V) : liftV (v - w) = liftV v - liftV w := funext fun _ => KC.ofK_sub ..
lemma liftV_dot (v w : V) : liftV v ⬝ᵥ liftV w = (v ⬝ᵥ w : K) := by
  simp [KC.ofK_sum, dotProduct, liftV]

lemma pair_grad :
    2 * KLT.pairU Hyp.η4 (grad4 f b) (grad4 (-e) s) = -(e : KC) * f * gap s b := by
  rw [grad4_eq, grad4_eq, eta_pair, smul_dotProduct, dotProduct_smul, liftV_dot,
    gap_eq, dotProduct_comm, smul_eq_mul, smul_eq_mul]
  push_cast
  linear_combination 2*(e : KC)*f*(1 - (spot s ⬝ᵥ spot b : K))*KC.I_sq

lemma deltaK_sq : deltaK e f s b ⬝ᵥ deltaK e f s b =
    (f - e)^2 + e*f*gap s b := by
  simp only [deltaK, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    spot_unit, gap_eq]
  rw [dotProduct_comm]
  ring

variable (c a : W) (tc : c ⬝ᵥ liftV (spot s) = 0) (ta : a ⬝ᵥ liftV (spot b) = 0)
    (nc : c ⬝ᵥ c = 0) (na : a ⬝ᵥ a = 0)

def meter4 (X : V4 KC) :=
  (grad4 f b ⬝ᵥ X)*(c ⬝ᵥ a) + KC.I * (skew e f (jump s b) c a ⬝ᵥ tail X)

lemma dot_tail (a : W) (X : V4 KC) : put 0 a ⬝ᵥ X = a ⬝ᵥ tail X := by
  rw [dotProduct, Fin.sum_univ_succ, Collar.put_zero, zero_mul, zero_add]
  simp only [Collar.put_succ]; rfl

include tc ta
lemma meter_eq (X : V4 KC) :
    KLT.current Hyp.η4 (grad4 f b) (grad4 (-e) s) (put 0 a) (put 0 c) X =
      meter4 e f s b c a X := by
  simp only [KLT.current, meter4, skew, jump, liftV_sub, grad4_eq, eta_pair, dot_tail,
    zero_mul, neg_zero, zero_add, dotProduct_smul, dotProduct_sub, tc, ta, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, KC.ofK_neg]
  rw [dotProduct_comm a c]
  ring

include nc na
lemma feed_slot (X Y : V4 KC)
    (hx : grad4 (-e) s ⬝ᵥ X = -(grad4 f b ⬝ᵥ X))
    (hy : grad4 (-e) s ⬝ᵥ Y = -(grad4 f b ⬝ᵥ Y)) :
    KLT.slot (feed (beam (-e) s c) (beam f b a)) X Y =
      -2 * meter4 e f s b c a X * meter4 e f s b c a Y +
      ((e : KC) * f * gap s b) * (c ⬝ᵥ a) *
        ((a ⬝ᵥ tail X)*(c ⬝ᵥ tail Y) + (c ⬝ᵥ tail X)*(a ⬝ᵥ tail Y)) := by
  have us : (Hyp.η4 : Net).IsSymm := isSymm_diagonal _
  change KLT.slot (-(Raw.d2N _ _ _)) _ _ = _
  rw [KLT.slot, neg_mulVec, dotProduct_neg, ← KLT.slot, beam, beam,
    KLT.double_copy _ _ us _ _ _ _ _ _
      _ _ _ _ hx hy]
  · simp only [pair_grad, eta_pair, zero_mul, neg_zero, zero_add,
      meter_eq _ _ _ _ _ _ tc ta, dot_tail, neg_mul, sub_neg_eq_add, dotProduct_comm a c]
  all_goals simp [eta_pair, nc, na, grad4_eq, dotProduct_smul, tc, ta]

omit tc ta nc na
lemma leg_self (i : Fin 3) :
    grad4 f b ⬝ᵥ leg (f - e) (deltaK e f s b) i = -KC.I * e * f * jump s b i := by
  rw [leg, grad4_eq, Collar.dot_put, smul_dotProduct, dotProduct_single, smul_eq_mul]
  simp only [liftV, jump, deltaK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma leg_cross (i : Fin 3) :
    grad4 (-e) s ⬝ᵥ leg (f - e) (deltaK e f s b) i = -(grad4 f b ⬝ᵥ leg (f - e) (deltaK e f s b) i) := by
  rw [leg_self, leg, grad4_eq, Collar.dot_put, smul_dotProduct, dotProduct_single, smul_eq_mul]
  simp only [liftV, jump, deltaK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma meter_leg (i : Fin 3) :
    meter4 e f s b c a (leg (f - e) (deltaK e f s b) i) = KC.I * current e f (jump s b) c a i := by
  rw [meter4, leg_self, leg, Collar.tail_put, dotProduct_single,
    current, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, liftV,
    KC.ofK_sub]
  ring

include tc ta nc na
lemma tidal_beam (D : Spectrum) :
    probeL (f - e) (deltaK e f s b) D (feed (beam (-e) s c) (beam f b a)) =
      electric 1 e f (jump s b) (deltaK e f s b) c a D := by
  simp only [probeL, LinearMap.coe_mk, AddHom.coe_mk, electric, KC.ofK_one, one_mul, zipWV,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [curlSlot, feed_slot _ _ _ _ _ _ tc ta nc na _ _ (leg_cross ..) (leg_cross ..),
    meter_leg, meter_leg]
  simp only [leg, Collar.tail_put, dotProduct_single, KC.ofK_sub]
  exact aux ..
where
  aux (w u x y q g d ci cj ai aj : KC) :
     w * (-2 * (KC.I*x) * (KC.I*y) + q*g*u*((ai*d)*(cj*d) + (ci*d)*(aj*d))) =
       2*(w*(x*y)) + (q * (d^2*g)) * u * (w*(ci*aj) + w*(ai*cj)) := by
    linear_combination -2*x*y*w*KC.I_sq

omit tc ta nc na
lemma meter_time :
    meter4 e e s b c a (put 1 0) = -(KC.I * e) * (c ⬝ᵥ a) := by
  simp [meter4, grad4_eq, Collar.dot_put, Collar.tail_put]

lemma delta_diag : deltaK e e s b = e • jump s b := (smul_sub ..).symm

lemma meter_space (v : V) (hv : spot s ⬝ᵥ v = spot b ⬝ᵥ v) :
    meter4 e e s b c a (put 0 (liftV (e • v))) =
      KC.I * e * e * (deck 1 (jump s b) (mid s b) c a ⬝ᵥ liftV v) := by
  have hm : mid s b ⬝ᵥ v = spot b ⬝ᵥ v := by
    rw [mid, smul_dotProduct, add_dotProduct, hv, smul_eq_mul]; ring
  have hs : skew e e (jump s b) c a = (e : KC) • skew 1 1 (jump s b) c a := by
    simp [skew, smul_sub, smul_smul]
  simp only [meter4, grad4_eq, Collar.dot_put, Collar.tail_put, mul_zero, zero_add,
    liftV_smul, deck, hs, dotProduct_smul, add_dotProduct, smul_dotProduct, liftV_dot, hm,
    smul_eq_mul, KC.ofK_one]
  ring

include tc ta nc na
lemma spin_beam (v : V) :
    spinL v (deltaK e e s b) (feed (beam (-e) s c) (beam e b a)) =
      pole 1 e e (jump s b) (mid s b) c a v := by
  have hv : spot s ⬝ᵥ cross3 v (jump s b) = spot b ⬝ᵥ cross3 v (jump s b) := by
    symm
    rw [← sub_eq_zero, ← sub_dotProduct, ← jump, dot_kcross3_right]
  change KC.I / K.pi * KLT.slot _ _ _ = _
  rw [delta_diag, cross3_smul_right, feed_slot _ _ _ _ _ _ tc ta nc na]
  · rw [meter_time, meter_space _ _ _ _ _ _ hv, Collar.tail_put, dotProduct_zero, dotProduct_zero,
      zero_mul, zero_mul, add_zero, mul_zero, add_zero, pole,
      show ((e : KC) + e)/2 = e from by ring]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination 2*KC.I*(K.pi : KC)⁻¹*c ⬝ᵥ a*(e : KC)^3*
      (deck 1 (jump s b) (mid s b) c a ⬝ᵥ liftV (cross3 v (jump s b))) * KC.I_sq
  · simp [grad4_eq, Collar.dot_put]
  · simp [grad4_eq, Collar.dot_put, liftV_smul, smul_dotProduct, dotProduct_smul, liftV_dot, hv]

end

def plus (e : K) (s : KS3) (u : Hel) :=
  ∑ j, u j • beam e s (wing s j)

def minus (e : K) (s : KS3) (u : Hel) :=
  ∑ i, conj (u i) • beam (-e) s (bar (wing s i))

def source (e f : K) (s b : KS3) (u w : Hel) := feed (minus e s u) (plus f b w)

section
variable (e f : K) (s b : KS3) (u w : Hel)

lemma source_probe (P : Net →ₗ[KC] KC) (D : Bell)
    (h : ∀ i j : Fin 2, P (feed (beam (-e) s (wing s i.rev)) (beam f b (wing b j))) =
      amp 1 1 e f (jump s b) (mid s b) (deltaK e f s b) (wing s i.rev) (wing b j) D) :
    P (source e f s b u w) = kip u (face e f s b D *ᵥ w) := by
  unfold source minus
  rw [map_sum, LinearMap.sum_apply, map_sum]
  simp only [kip_hel, plus, mulVec, dotProduct, face, of_apply]
  simp only [map_smul, LinearMap.smul_apply, map_sum, h, ← wing_rev, smul_eq_mul]
  simp_rw [mul_comm (amp ..) (w _), Finset.mul_sum, mul_left_comm (w _) (conj _)]

lemma trans_wing (i : Fin 2) : wing s i ⬝ᵥ liftV (spot s) = 0 := by
  rw [dotProduct_comm, wing_trans]

lemma probe_source (D : Spectrum) :
    probeL (f - e) (deltaK e f s b) D (source e f s b u w) = kip u (face e f s b (D, 0) *ᵥ w) := by
  refine source_probe _ _ _ _ _ _ _ _ fun i j => ?_
  rw [tidal_beam _ _ _ _ _ _ (trans_wing ..) (trans_wing ..) (wing_null ..) (wing_null ..), amp, pole]
  have hl : liftV 0 = 0 := funext fun _ => KC.ofK_zero
  simp [zero_kcross3, hl]

lemma spin_source (v : V) :
    spinL v (deltaK e e s b) (source e e s b u w) = kip u (face e e s b (0, v) *ᵥ w) := by
  refine source_probe _ _ _ _ _ _ _ _ fun i j => ?_
  rw [spin_beam _ _ _ _ _ (trans_wing ..) (trans_wing ..) (wing_null ..) (wing_null ..), amp]
  simp [electric, dab, zipWV]

lemma plus_zero : plus e s 0 = 0 := by simp [plus]
lemma minus_zero : minus e s 0 = 0 := by simp [minus]

lemma source_hit (h : source e f s b u w ≠ 0) : u ≠ 0 ∧ w ≠ 0 := by
  constructor
  · intro hu
    exact h (by rw [source, hu, minus_zero, map_zero, LinearMap.zero_apply])
  · intro hw
    exact h (by rw [source, hw, plus_zero, map_zero])

end

section

variable {X R : Type} [Reps X R] {S : Set X}

omit [Zoom] in
@[scoped zmove]
lemma move_put {A Y : Type} [Reps A Y] :
    ∀ {t : X → A} {v}, LiftsOn t S → LiftsOn v S →
      LiftsOn (fun x => put (t x) (v x)) S := by
  intro _ _ ht hv
  apply LiftsOn.pi
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Collar.put_zero]
  · simpa only [Collar.put_succ] using hv.apply i

@[scoped zmove]
lemma arc_put {A : Type} [Arcs A] :
    ∀ {t : K → A} {v}, Arc t → Arc v →
      Arc (fun x => put (t x) (v x)) := by
  intro _ _ ht hv i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Collar.put_zero]
  · simpa only [Collar.put_succ] using hv i

@[scoped zmove]
theorem move_mom :
    ∀ {e s}, LiftsOn e S → LiftsOn s S →
      LiftsOn (fun x => mom (e x) (s x)) S := by
  unfold mom
  zmove
  intros; exact Set.mapsTo_univ ..

@[scoped zmove]
theorem move_wind :
    ∀ {v}, LiftsOn v S →
      LiftsOn (fun x => wind (v x)) S := by
  unfold wind
  zmove

@[scoped zmove]
theorem move_beam :
    ∀ {e s c}, LiftsOn e S → LiftsOn s S → LiftsOn c S →
      LiftsOn (fun x => beam (e x) (s x) (c x)) S := by
  unfold beam grad4 KLT.ray
  dsimp only
  zmove

@[scoped zmove]
theorem move_plus :
    ∀ {e s u}, LiftsOn e S → LiftsOn s S → LiftsOn u S →
      LiftsOn (fun x => plus (e x) (s x) (u x)) S := by
  unfold plus wing
  zmove <;> intros <;> exact Set.mapsTo_univ ..

@[scoped zmove]
theorem move_minus :
    ∀ {e s u}, LiftsOn e S → LiftsOn s S → LiftsOn u S →
      LiftsOn (fun x => minus (e x) (s x) (u x)) S := by
  unfold minus wing
  zmove <;> intros <;> exact Set.mapsTo_univ ..

@[scoped zmove]
theorem move_source :
    ∀ {e f s b u w},
      LiftsOn e S → LiftsOn f S → LiftsOn s S →
      LiftsOn b S → LiftsOn u S → LiftsOn w S →
      LiftsOn (fun x => source (e x) (f x) (s x) (b x) (u x) (w x)) S := by
  intro _ _ _ _ _ _ he hf hs hb hu hw
  exact (move_minus he hs hu).bilinear (move_plus hf hb hw) (feed.restrictScalars₁₂ K K)

end

@[scoped zmove]
theorem arc_mom [ArcTheory] :
    ∀ {e s}, Arc e → Arc s →
      Arc (fun x => mom (e x) (s x)) := by
  unfold mom
  zmove

@[scoped zmove]
theorem arc_wind :
    ∀ {v}, Arc v →
      Arc (fun x => wind (v x)) := by
  unfold wind
  zmove

section
variable [ArcTheory]

@[scoped zmove]
theorem arc_beam :
    ∀ {e s c}, Arc e → Arc s → Arc c →
      Arc (fun x => beam (e x) (s x) (c x)) := by
  unfold beam grad4 KLT.ray
  dsimp only
  zmove

@[scoped zmove]
theorem arc_plus :
    ∀ {e s u}, Arc e → Arc s → Arc u →
      Arc (fun x => plus (e x) (s x) (u x)) := by
  unfold plus wing
  zmove

@[scoped zmove]
theorem arc_minus :
    ∀ {e s u}, Arc e → Arc s → Arc u →
      Arc (fun x => minus (e x) (s x) (u x)) := by
  unfold minus wing
  zmove

@[scoped zmove]
theorem arc_source :
    ∀ {e f s b u w}, Arc e → Arc f → Arc s → Arc b → Arc u → Arc w →
      Arc (fun x => source (e x) (f x) (s x) (b x) (u x) (w x)) := by
  intro _ _ _ _ _ _ he hf hs hb hu hw
  exact (arc_minus he hs hu).bilinear (arc_plus hf hb hw) (feed.restrictScalars₁₂ K K)

end

open KSpin

section
variable {e : K} (he : 0 < e) (s : KS3)
include he

lemma flatCov_here : flatCov (here e s) = mom e s := by
  have hd : (Pack.dir (here e s)).1 = spot s :=
    congrArg Subtype.val (Pack.dir_smul (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr he).ne') _)
  funext i
  rw [flatCov, Hyp.η4, Pi.smul_apply, mulVec_diagonal, mom, smul_eq_mul]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [nullVec_time, erg_here he, Collar.put_zero, Collar.put_zero]; ring
  · have h : nullVec (asSpin (here e s)) i.succ = 2*erg (here e s) * (Pack.dir (here e s)).1 i :=
      congrFun (nullVec_space (here e s)) i
    rw [h, hd, erg_here he, Collar.put_succ, Collar.put_succ, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma spin_here (i : Fin 3) :
    spinOne (asSpin (here e s)) i = ((4*e : K) : KC) * spark s i := by
  have h : (2*e.sqrt)^2 = 4*e := by rw [mul_pow, K.sq_sqrt he.le]; ring
  rw [here, asSpin_smul, ← peel, spinOne_smul, ← KC.ofK_pow, h]
  rfl

lemma flatAmp_here (u : Hel) :
    flatAmp (here e s) u = (plus e s u).1 := by
  rw [plus, Fin.sum_univ_two, wing_zero, wing_one]
  ext i j : 1
  simp only [flatAmp, erg_here he, Matrix.smul_apply, Collar.block, of_apply, beam, KLT.ray, Prod.fst_add,
    Prod.smul_fst, Matrix.add_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals simp only [Collar.put_zero, Collar.put_succ, Pi.zero_apply, zero_mul, mul_zero,
    smul_zero, add_zero]
  simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, pol, of_apply, spin_here he, map_mul,
    KC.conj_ofK, smul_eq_mul, KC.smul_def, bar]
  push_cast
  have : (e : KC) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  ring

end

section
variable (e : K) (s : KS3) (u : Hel)
lemma plus_smul (c : K) : plus e s (c • u) = c • plus e s u := by
  simp only [plus, Pi.smul_apply, smul_assoc, Finset.smul_sum]

lemma minus_val :
    (minus e s u).1 = (plus e s u).1.map (starRingEnd KC) := by
  have h (x : W) (i : Fin 4) : put 0 (bar x) i = conj (put 0 x i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · rw [Collar.put_succ, Collar.put_succ]; rfl
  ext i j : 1
  simp only [minus, plus, beam, KLT.ray, Prod.fst_sum, Prod.smul_fst,
    map_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, map_sum, map_mul, map_ofNat, h]

def streak (v : V4 K) (w : JetC) : Prop :=
  (∀ i, w.2.1 i = wind v i • w.1) ∧
  ∀ i j, w.2.2 i j = (wind v i * wind v j) • w.1

lemma rows_streak (a : Fin 2 → KC) (c : Fin 2 → W) :
    streak (mom e s) (∑ i, a i • beam e s (c i)) := by
  constructor
  · intro i
    simp only [beam, KLT.ray, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, grad4, smul_comm _ (wind (mom e s) i)]
  · intro i j
    simp only [beam, KLT.ray, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, grad4, smul_comm _ (wind (mom e s) i * wind (mom e s) j)]

lemma plus_streak : streak (mom e s) (plus e s u) := rows_streak _ _ _ _
lemma minus_streak : streak (mom (-e) s) (minus e s u) := rows_streak _ _ _ _

end

end

/-!
## Waves in modes

Change wave integrals to energy-helicity variables; prolong the
plane wave expansion for the quadratically generated metric source and
its derived curvatures.
-/

open scoped ZoomCalc.ZMove.Side ZoomCalc.ZReel
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

open Ext Cal
open Collar (put tail V4 M4)

/-! ## Differentiating the plane integrals -/

def hum (m y : V4 K) : KC := KC.phase (m ⬝ᵥ y)

@[scoped zmove]
lemma move_hum {X R : Type} [Reps X R] {S : Set X} :
    ∀ {m y}, LiftsOn m S → LiftsOn y S → LiftsOn (fun x => hum (m x) (y x)) S := by
  unfold hum
  zmove

lemma price_mom {p : ℝ} {e : K} (h : Price p e) (s : KS3) :
    Price p (mom e s) := by
  have hx := h.smul (price_spot s)
  rw [add_zero] at hx
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h.neg
  · rw [mom, Collar.put_succ]
    exact hx i

def run (y : V4 K) (i : Fin 4) (q : ℝ) (t : K) :=
  y + (t * mon (-q)) • Pi.single i 1

lemma has_step (q : ℝ) {y : V4 K} {i : Fin 4} {F : V4 K → KC} {a : KC}
    (h : HasDifZ (fun t => F (run y i q t)) 0 (mon (-q))⁻¹ a) :
    HasDifZ F y (Pi.single i 1) a := by
  refine h.congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [run, zero_add, smul_eq_mul, inv_mul_cancel_right₀ (mon_pos _).ne']

section
variable [ElemTheory] (m y : V4 K) (i : Fin 4) (q : ℝ) (c : KC)

lemma run_arc (hq : c ≠ 0 → Price q m) :
    Arc (fun t => hum m (run y i q t) * c) := by
  by_cases hc : c = 0
  · simp only [hc, mul_zero]; exact Arc.const 0
  simp only [hum, run, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  zmove
  intro t ht
  rw [zero_mul, zero_mul, add_zero, add_sub_cancel_left]
  zprice [hq hc i, (show High 0 t from ht)]

lemma run_has :
    HasDifZ (fun t => hum m (run y i q t) * c) 0 (mon (-q))⁻¹
      (hum m y * (wind m i * c)) := by
  have ha : HasDifZ (fun t => m ⬝ᵥ run y i q t) 0 (mon (-q))⁻¹ (m i) := by
    simp only [run, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    have h : HasDifZ (fun t => t) 0 (mon (-q))⁻¹ _ := .id
    simpa only [mul_zero, add_zero, zero_add, inv_mul_cancel₀ (mon_pos _).ne', one_mul] using
      (HasDifZ.const (m ⬝ᵥ y)).add ((h.mul (.const (mon (-q)))).mul (.const (m i)))
  have hz : run y i q 0 = y := by rw [run, zero_mul, zero_smul, add_zero]
  simpa only [mul_zero, add_zero, hz, mul_assoc, hum, wind] using ha.phase.mul (.const c)
end

lemma entry_int {X ι κ A : Type} [Finite ι] [Finite κ]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (μ : MeasureZ X) (f : X → Matrix ι κ A) (i j) :
    integralZ μ f i j = ∫ᶻ x, f x i j ∂μ :=
  map_integralZ μ f (entryLinearMap K A i j)

section
variable [GenericTheory] [IntegrationTheory] [ElemTheory] [KAreaRender]

lemma D_hum (q : ℝ)
    {m : KS3 → K → V4 K} {C : KS3 → K → KC}
    (hm : Lifts (fun p : KS3 × K => m p.1 p.2))
    (hc : Lifts (fun p : KS3 × K => C p.1 p.2))
    (hs : ∀ s e, C s e ≠ 0 → Price q e ∧ Price q (m s e))
    (y : V4 K) (i : Fin 4) :
    D i (fun t => ∫ᶻ s, (∫ᶻ e, hum (m s e) t * C s e) ∂kProb3) y =
      ∫ᶻ s, (∫ᶻ e, hum (m s e) y * (wind (m s e) i * C s e)) ∂kProb3 := by
  apply HasDifZ.difZ
  apply has_step q
  zreel [0, q]
  · zmove [hm, hc]; zside
  · exact fun _ _ _ _ hn => ⟨trivial, (hs _ _ (right_ne_zero_of_mul hn)).1⟩
  · exact fun _ _ => run_arc _ _ _ _ _ (fun h => (hs _ _ h).2)
  · exact zero_mem_delta
  · exact fun _ _ => run_has _ _ _ _ _

lemma single_expansion (q : ℝ)
    {m : KS3 → K → V4 K} {C : KS3 → K → JetC} {F : V4 K → Net}
    (hm : Lifts (fun p : KS3 × K => m p.1 p.2))
    (hc : Lifts (fun p : KS3 × K => C p.1 p.2))
    (hs : ∀ s e, C s e ≠ 0 → Price q e ∧ Price q (m s e))
    (hd : ∀ s e, streak (m s e) (C s e))
    (hf : ∀ y, F y = ∫ᶻ s, (∫ᶻ e, hum (m s e) y • (C s e).1) ∂kProb3)
    (y : V4 K) :
    WAction.jet F y = ∫ᶻ s, (∫ᶻ e, hum (m s e) y • C s e) ∂kProb3 := by
  have one (y : V4 K) (i : Fin 4) :
      EE.Spot.dm F y i = ∫ᶻ s, (∫ᶻ e, hum (m s e) y • (C s e).2.1 i) ∂kProb3 := by
    ext a b : 1
    simp only [EE.Spot.dm, hf, of_apply, entry_int, (hd _ _).1, Matrix.smul_apply, smul_eq_mul]
    exact D_hum q hm (by zmove [hc]) (fun s e hn => hs s e fun h => hn (by rw [h]; rfl)) y i
  apply Prod.ext
  · simp only [WAction.jet, hf, fst_integralZ, Prod.smul_fst]
  apply Prod.ext
  · funext i
    simp only [WAction.jet, one, snd_integralZ, fst_integralZ, Prod.smul_snd, Prod.smul_fst,
      integralZ_apply, Pi.smul_apply]
  funext i j
  have h2 (s e) : (C s e).2.2 i j = wind (m s e) i • (C s e).2.1 j := by
    rw [(hd s e).1, (hd s e).2, smul_smul]
  simp only [WAction.jet, snd_integralZ, Prod.smul_snd, integralZ_apply, Pi.smul_apply, h2]
  rw [EE.Spot.ddm, EE.Spot.dm]
  ext a b : 1
  simp only [of_apply, one, entry_int, Matrix.smul_apply, smul_eq_mul]
  exact D_hum q hm (by zmove [hc]) (fun s e hn => hs s e fun h => hn (by rw [h]; rfl)) y i

end

abbrev Pairing := KS3 × K × KS3 × K

namespace Pairing

abbrev s (z : Pairing) := z.1
abbrev e (z : Pairing) := z.2.1
abbrev b (z : Pairing) := z.2.2.1
abbrev f (z : Pairing) := z.2.2.2
def ω (z : Pairing) := z.f - z.e
def k (z : Pairing) := deltaK z.e z.f z.s z.b
def m (z : Pairing) := put (-z.ω) z.k

@[scoped zmove] lemma zs (z : Pairing) : z.s = z.1 := rfl
@[scoped zmove] lemma ze (z : Pairing) : z.e = z.2.1 := rfl
@[scoped zmove] lemma zb (z : Pairing) : z.b = z.2.2.1 := rfl
@[scoped zmove] lemma zf (z : Pairing) : z.f = z.2.2.2 := rfl
@[scoped zmove] lemma zω (z : Pairing) : z.ω = z.f - z.e := rfl
@[scoped zmove] lemma zk (z : Pairing) : z.k = z.f • spot z.b - z.e • spot z.s := rfl

lemma m_eq (z : Pairing) : z.m = mom (-z.e) z.s + mom z.f z.b := by
  funext i
  rw [m, ω, k, deltaK, mom, mom, neg_neg, neg_smul, Pi.add_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Collar.put_zero, Collar.put_zero, Collar.put_zero, neg_sub, sub_eq_add_neg]
  · rw [Collar.put_succ, Collar.put_succ, Collar.put_succ, sub_eq_add_neg, add_comm, Pi.add_apply]

attribute [scoped zmove] m_eq

abbrev Paid (q : ℝ) (z : Pairing) := Price q z.e ∧ Price q z.f

lemma price_m {q : ℝ} {z : Pairing} (hz : z.Paid q) : Price q z.m := by
  rw [m_eq]
  exact (price_mom hz.1.neg _).add (price_mom hz.2 _)

end Pairing

open scoped Pairing

def bothWays (g : Pairing → KC) :=
  ∫ᶻ s, (∫ᶻ e, ∫ᶻ b, (∫ᶻ f, g (s, e, b, f)) ∂kProb3) ∂kProb3

/-- Real part of a superposition of pairs of waves. -/
def heard (y : V4 K) (C : Pairing → KC) :=
  (bothWays fun z => hum z.m y * C z).re

section
variable [GenericTheory] [IntegrationTheory] [ElemTheory] [KAreaRender]

lemma D_heard (q : ℝ) {C : Pairing → KC} (hc : Lifts C) (hs : ∀ z, C z ≠ 0 → z.Paid q)
    (y : V4 K) (i : Fin 4) :
    D i (fun t => heard t C) y = heard y (fun z => wind z.m i * C z) := by
  apply HasDifZ.difZ
  unfold heard
  refine HasDifZ.linear ?_ KC.reₗ
  apply has_step q
  unfold bothWays
  zreel [0, q, 0, q]
  · zmove [hc]; zside
  · intro _ _ x _ hn
    have h := hs x (right_ne_zero_of_mul hn)
    exact ⟨trivial, h.1, trivial, h.2⟩
  · exact fun x _ => run_arc _ _ _ _ _ (fun hn => Pairing.price_m (hs x hn))
  · exact zero_mem_delta
  · exact fun _ _ => run_has _ _ _ _ _

lemma dd_heard (q : ℝ) {ι : Type} {F : V4 K → Matrix ι ι K}
    {C : Pairing → KC} (hc : Lifts C) (hs : ∀ z, C z ≠ 0 → z.Paid q)
    (y : V4 K) (i j : Fin 4) (a b : ι)
    (hf : ∀ t, F t a b = heard t C) :
    EE.Spot.ddm F y i j a b =
      heard y (fun z => -(z.m i : KC) * z.m j * C z) := by
  simp only [EE.Spot.ddm, EE.Spot.dm, of_apply, hf, D_heard q hc hs]
  rw [D_heard q (by zmove [hc]) (fun z hn => hs z (right_ne_zero_of_mul hn))]
  apply congrArg
  funext z
  rw [← mul_assoc, wind, wind, mul_mul_mul_comm, ← sq, KC.I_sq, neg_one_mul, ← neg_mul]

end

section
variable (y : V4 K) (C B : Pairing → KC)

lemma heard_add : heard y C + heard y B = heard y (fun z => C z + B z) := by
  simp only [heard, bothWays, mul_add, integralZ_add, KC.add_re]

lemma heard_sub : heard y C - heard y B = heard y (fun z => C z - B z) := by
  simp only [heard, bothWays, mul_sub, integralZ_sub, KC.sub_re]

lemma heard_scale (c : K) : c * heard y C = heard y (fun z => (c : KC) * C z) := by
  simp only [heard, bothWays, mul_left_comm _ (c : KC), integralZ_const_mul_c, KC.mul_re,
    KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]

lemma heard_sum {ι : Type} [Fintype ι] (L : ι → Pairing → KC) :
    ∑ i, heard y (L i) = heard y (fun z => ∑ i, L i z) := by
  simp only [heard, bothWays, Finset.mul_sum, integralZ_sum, KC.re_sum]

end

/-! ## Plane expansion of the wave -/

def weight (e : K) := 4*K.pi * root e

/-- Positive wave density in energy-spinor variables. -/
def tone (x : Rad) (e : K) (s : KS3) :=
  weight e • load x e s

lemma tone_hit {x : Rad} {e : K} {s : KS3} (h : tone x e s ≠ 0) :
    load x e s ≠ 0 := (smul_ne_zero_iff.mp h).2

section
variable {p : ℝ} {x : Rad} (hx : RadBand p x)
include hx

lemma tone_shell {e : K} {s : KS3} (h : tone x e s ≠ 0) :
    Shell p e := load_shell hx (tone_hit h)

lemma lifts_tone [ElemTheory] : Lifts (Function.uncurry (tone x)) := by
  unfold Function.uncurry tone weight
  zmove [(sails_load hx).lift]

def song (x : Rad) (y : V4 K) (z : Sp) :=
  KC.phase (flatCov z ⬝ᵥ y) • flatAmp z (x z)

lemma song_polar (y : V4 K) (z : Sp) :
    song x y z =
      hum (mom (erg z) (KSph.toSph z)) y • (plus (erg z) (KSph.toSph z) (x z)).1 := by
  by_cases hn : z = 0
  · subst z
    have hz : x 0 = 0 := by_contra fun h => (hx.annular _ h) .zero
    simp only [song, flatAmp, erg, zero_dotProduct, zero_div, zero_pow two_ne_zero, mul_zero,
      _root_.inv_zero, zero_smul, smul_zero, hz, plus_zero, Prod.fst_zero]
  unfold song hum
  rw [← flatCov_here (erg_pos.mpr hn), ← flatAmp_here (erg_pos.mpr hn), here_sph]

lemma song_hit {y z} (h : song x y z ≠ 0) : x z ≠ 0 := fun hz =>
  h (by rw [song_polar hx, hz, plus_zero, Prod.fst_zero, smul_zero])

lemma lifts_song (y : V4 K) : Lifts (song x y) := by
  refine .glue₂ (.ne .id (.const 0)) (.high .id p) ?_ ?_ ?_
  · intro z _
    by_cases h : z = 0
    · exact .inr (by subst z; exact .zero)
    · exact .inl h
  · rw [funext (song_polar hx y)]
    zmove [hx.band.lifts, @liftsOn_toSph] <;> zside
  · refine (LiftsOn.const 0).congr (fun z hz => Eq.symm ?_)
    exact by_contra fun hn => hx.annular _ (song_hit hx hn) hz.2

variable [IntegrationTheory] [SpinTheory]

lemma waves (y : V4 K) :
    waveFlat x y = ∫ᶻ s,
      (∫ᶻ e, hum (mom e s) y • (plus e s (tone x e s)).1) ∂kProb3 := by
  have h := integrableZ_volumeZ.mpr
    ⟨lifts_song hx y, _, fun _ hn => hx.band.support _ (song_hit hx hn)⟩
  refine (volumeZ_erg h).trans (integralZ_congr' fun s _ => integralZ_congr' fun e _ => ?_)
  change _ • song _ _ (here e s) = _
  rw [song_polar hx, jac_root, tone, weight, load, smul_smul,
    mul_assoc (4*K.pi), ← sq, plus_smul, Prod.smul_fst, smul_comm (hum (mom e s) y)]
  by_cases hr : root e = 0
  · rw [hr, zero_pow two_ne_zero, mul_zero, zero_smul, zero_smul]
  rw [erg_here (root_support hr), sph_here (root_support hr)]

lemma waves_bar (y : V4 K) :
    waveBar (waveFlat x) y = ∫ᶻ s,
      (∫ᶻ e, hum (mom (-e) s) y • (minus e s (tone x e s)).1) ∂kProb3 := by
  have h (e s) : mom (-e) s = - mom e s := by
    funext i
    rw [mom, mom, neg_smul, Pi.neg_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Collar.put_zero, Collar.put_zero]
    · rw [Collar.put_succ, Collar.put_succ, Pi.neg_apply]
  ext i j : 1
  simp only [waveBar, waves hx, map_apply, entry_int, conj_integralZ, Matrix.smul_apply,
    smul_eq_mul, map_mul, hum, KC.conj_phase, h, neg_dotProduct, minus_val]

variable [GenericTheory] [ElemTheory] [KAreaRender]

lemma waves_jet (y : V4 K) :
    WAction.jet (waveFlat x) y = ∫ᶻ s,
      (∫ᶻ e, hum (mom e s) y • plus e s (tone x e s)) ∂kProb3 := by
  refine single_expansion (-2*p) (by zmove) (by zmove [lifts_tone hx]; zside) ?_
    (fun _ _ => plus_streak ..) (waves hx) y
  intro s e h
  have he := (tone_shell hx (fun g => h (by rw [g, plus_zero]))).price
  exact ⟨he, price_mom he _⟩

lemma waves_bar_jet (y : V4 K) :
    WAction.jet (waveBar (waveFlat x)) y = ∫ᶻ s,
      (∫ᶻ e, hum (mom (-e) s) y • minus e s (tone x e s)) ∂kProb3 := by
  refine single_expansion (-2*p) (by zmove) (by zmove [lifts_tone hx]; zside) ?_
    (fun _ _ => minus_streak ..) (waves_bar hx) y
  intro s e h
  have he := (tone_shell hx (fun g => h (by rw [g, minus_zero]))).price
  exact ⟨he, price_mom he.neg _⟩

end

/-! ## Source expansion -/

section
open WAction

lemma const_D (y : V4 K) (i) (a : KC) : D i (fun _ => a) y = 0 :=
  (HasDifZ.const _).difZ

lemma wjet_eq (F : V4 K → Net) (y : V4 K) :
    wjet 1 F y = jet F y := by
  simp only [wjet, Raw.weight, dz, ddz, Pi.one_apply, map_one, const_D, one_smul, mul_zero,
    zero_smul, sub_zero, one_pow, of_apply, add_zero, smul_zero]

lemma flat_data (y : V4 K) :
    data 1 0 (fun _ => (Hyp.η4 : Net)) y = KLT.flat Hyp.η4 Hyp.η4 := by
  have h : (Hyp.η4 : Net)⁻¹ = Hyp.η4 := by
    refine inv_eq_left_inv ?_
    rw [Hyp.η4, diagonal_mul_diagonal, ← diagonal_one]
    apply congrArg
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Collar.put_succ]
  rw [data, wjet_eq, jet, h]
  unfold EE.Spot.ddm EE.Spot.dm
  simp only [const_D, of_apply]
  rfl

lemma flatSource_feed (x : Rad) (y : V4 K) (a b) :
    flatSource x y a b =
      (feed (jet (waveBar (waveFlat x)) y) (jet (waveFlat x) y) a b).re := by
  simp only [flatSource, d2N, d2T, wjet_eq, flat_data, Matrix.neg_apply, map_apply]
  rw [← KC.neg_re]
  rfl

end

/-- Source density in pair variables: amplitude at the difference mode
for the given pair. -/
def duet (x : Rad) (z : Pairing) : Net :=
  source z.e z.f z.s z.b (tone x z.e z.s) (tone x z.f z.b)

lemma duet_hit {x z} (h : duet x z ≠ 0) :
    tone x z.e z.s ≠ 0 ∧ tone x z.f z.b ≠ 0 :=
  source_hit (h := h)

lemma feed_left {X : Type} (μ : MeasureZ X) (F : X → JetC) (w : JetC) :
    feed (integralZ μ F) w = ∫ᶻ x, feed (F x) w ∂μ :=
  map_integralZ_c μ F (feed.flip w)

lemma feed_hum (x : Rad) (z : Pairing) (y : V4 K) :
    feed
      (hum (mom (-z.e) z.s) y • minus z.e z.s (tone x z.e z.s))
      (hum (mom z.f z.b) y • plus z.f z.b (tone x z.f z.b)) =
      hum z.m y • duet x z := by
  rw [map_smul feed, LinearMap.smul_apply, map_smul, smul_smul, Pairing.m_eq,
    hum, hum, hum, add_dotProduct, KC.phase_add]
  rfl

section
variable {p : ℝ} {x : Rad} (hx : RadBand p x)
include hx

lemma lifts_duet [ElemTheory] : Lifts (duet x) := by
  unfold duet
  zmove [lifts_tone hx] <;> zside

lemma paid_duet (z : Pairing) (h : duet x z ≠ 0) : z.Paid (-2*p) :=
  ⟨(tone_shell hx (duet_hit h).1).price, (tone_shell hx (duet_hit h).2).price⟩

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [KAreaRender] [SpinTheory]

lemma source_expansion (y : V4 K) (i j) :
    flatSource x y i j = heard y (fun z => duet x z i j) := by
  rw [flatSource_feed, waves_bar_jet hx, waves_jet hx, heard, bothWays]
  simp only [feed_left]
  simp only [map_integralZ_c, entry_int]
  apply congrArg
  refine integralZ_congr' fun s _ => integralZ_congr' fun e _ =>
    integralZ_congr' fun b _ => integralZ_congr' fun f _ => ?_
  exact congrArg (fun m : Net => m i j) (feed_hum x (s, e, b, f) y)

lemma source_dd (y : V4 K) (a b i j) :
    EE.Spot.ddm (flatSource x) y a b i j =
      heard y (fun z => -(z.m a : KC) * z.m b * duet x z i j) :=
  dd_heard (-2*p) (by zmove [lifts_duet hx])
    (fun z h => paid_duet hx z (fun g => h (by rw [g]; rfl))) y a b i j
    (fun t => source_expansion hx t i j)

end

lemma leg_dot (ω : K) (k : V) (i) (u : V4 KC) :
    leg ω k i ⬝ᵥ u = (k i : KC) * u 0 + ω * u i.succ := by
  rw [leg, dotProduct, Fin.sum_univ_succ, Collar.put_zero]
  simp only [Collar.put_succ]
  change _ + (Pi.single i (ω : KC) ⬝ᵥ tail u) = _
  rw [single_dotProduct]
  rfl

lemma curl_eq (ω : K) (k : V) (H : Net) (i j) :
    curlSlot ω k H i j =
      (k i : KC)*((k j : KC)*H 0 0 + ω*H 0 j.succ) +
      ω*((k j : KC)*H i.succ 0 + ω*H i.succ j.succ) := by
  rw [curlSlot, KLT.slot, leg_dot, mulVec, dotProduct_comm, leg_dot,
    mulVec, dotProduct_comm (H i.succ), leg_dot]

section
variable [GenericTheory] [IntegrationTheory] [ElemTheory] [KAreaRender] [SpinTheory]
variable {p : ℝ} {x : Rad} (hx : RadBand p x)
include hx

lemma ribbon_expansion (y : V4 K) (i j) :
    ribbon (flatSource x) y i j = heard y fun z => curlSlot z.ω z.k (duet x z) i j := by
  simp only [ribbon, source_dd hx, of_apply, heard_add, heard_sub]
  apply congrArg
  funext z
  simp only [Pairing.m, Collar.put_zero, Collar.put_succ, curl_eq, KC.ofK_neg]
  ring

lemma ribbon_dd (y : V4 K) (a b i j : Fin 3) :
    EE.Spot.ddm (ribbon (flatSource x)) y a.succ b.succ i j =
      heard y fun z => -(z.k a : KC) * z.k b * curlSlot z.ω z.k (duet x z) i j := by
  rw [dd_heard (-2*p) _ _ _ _ _ _ _ (fun t => ribbon_expansion hx t i j)]
  · simp only [Pairing.m, Collar.put_succ]
  · simp only [curl_eq]
    zmove [lifts_duet hx] <;> zside
  · exact fun z hn => paid_duet hx z (fun h => hn (by rw [h]; simp [curl_eq]))

lemma load_expansion (y : V4 K) (D : Spectrum) :
    Spectrum.dot D (flatLoad (flatSource x) y) =
      heard y fun z => probeL z.ω z.k D (duet x z) := by
  simp only [Spectrum.dot, flatLoad, EE.pair, ribbon_dd hx, ribbon_expansion hx,
    heard_scale, heard_sum, heard_add]
  apply congrArg
  funext z
  rw [sum_22]
  simp only [probeL, LinearMap.coe_mk, AddHom.coe_mk, dab, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, KC.ofK_sub, KC.ofK_sum, KC.ofK_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, neg_mul, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  apply congrArg
  iterate 4 refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

end

/-! The integrands for reading a pole and a tide, before applying the
spatial kernels. The pole reader expects an additional direction n. -/

def gust (v : V) (H : Net) (n : V) : KC :=
  liftV (cross3 v n) ⬝ᵥ tail (H 0)

def swell (x : Rad) (D : Bell) (z : Pairing) : KC :=
  kip (tone x z.e z.s) (face z.e z.f z.s z.b D *ᵥ tone x z.f z.b)

lemma swell_hit {x D z} (h : swell x D z ≠ 0) :
    tone x z.e z.s ≠ 0 ∧ tone x z.f z.b ≠ 0 ∧ D ≠ 0 := by
  unfold swell at h
  obtain ⟨a, b⟩ := kip_hit h
  exact ⟨a, fun g => b (by rw [g, mulVec_zero]), fun g => b (by rw [g, face_zero, zero_mulVec])⟩

lemma gust_slot (v k : V) (H : Net) :
    KC.I / K.pi * gust v H k = spinL v k H := by
  change _ = KC.I / K.pi * KLT.slot H _ _
  rw [KLT.slot, dotProduct, Fin.sum_univ_succ, Collar.put_zero]
  simp only [Collar.put_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
  rw [mulVec, dotProduct_comm, dot_tail]; rfl

lemma gust_swell (x : Rad) (v : V) (s b : KS3) (e : K) :
    KC.I / K.pi * gust v (duet x (s, e, b, e)) (deltaK e e s b) =
      swell x (0, v) (s, e, b, e) := by
  rw [gust_slot]
  exact spin_source ..

lemma gust_hit {v H n} (h : gust v H n ≠ 0) : H ≠ 0 := by
  rintro rfl
  exact h (dotProduct_zero _)

def gustL (v : V) (H : Net) : V →ₗ[K] KC where
  toFun := gust v H
  map_add' n m := by
    rw [gust, kcross3_add, liftV_add, add_dotProduct]; rfl
  map_smul' c n := by
    rw [gust, cross3_smul_right, liftV_smul, smul_dotProduct, peel]; rfl

section

variable {X R : Type} [Reps X R] {S : Set X}

@[scoped zmove]
theorem move_gust :
    ∀ {v H n}, LiftsOn v S → LiftsOn H S → LiftsOn n S →
      LiftsOn (fun x => gust (v x) (H x) (n x)) S := by
  unfold gust Collar.tail
  zmove

end

@[scoped zmove]
theorem arc_gust :
    ∀ {v H n}, Arc v → Arc H → Arc n →
      Arc (fun x => gust (v x) (H x) (n x)) := by
  unfold gust Collar.tail
  zmove

lemma lifts_swell [ElemTheory] {p : ℝ} {x : Rad} (hx : RadBand p x) :
    Lifts (fun p : Bell × Pairing => swell x p.1 p.2) := by
  unfold swell
  zmove [lifts_tone hx] <;> zside

section
variable [GenericTheory] [IntegrationTheory] [ElemTheory] [KAreaRender] [SpinTheory]
variable {p : ℝ} {x : Rad} (hx : RadBand p x)
include hx

lemma read_tide (y : V4 K) (D : Spectrum) :
    Spectrum.dot D (flatLoad (flatSource x) y) =
      heard y (swell x (D, 0)) := by
  rw [load_expansion hx]
  exact congrArg _ (funext fun _ => probe_source ..)

lemma read_spin (y : V4 K) (v n : V) :
    v ⬝ᵥ cross3 n (tail (flatSource x y 0)) =
      heard y fun z => gust v (duet x z) n := by
  rw [← kcross3_dot]
  change ∑ i, cross3 v n i * flatSource x y 0 i.succ = _
  simp only [source_expansion hx, heard_scale, heard_sum]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
