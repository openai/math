module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.Proof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI

-- internal

/-!
# Properties of plane coefficients (Beam.6)

* A scalar recursion for the reduced coefficients in a special common gauge.
* Vanishing via polarization at the output.
* Nonvanishing via explicit low-order calculation.
* API at the end; includes wire coefficients.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace Plane.Proof
open scoped ER.Tensor

open ER
open Complex (I)
open Finset

variable {n : ℕ}

lemma pure_readout {P : Collision n} {v} (h : P.Ok) (hv : Physical P v)
    (z : Fin n → ℂ) (j : Fin n → Hel)
    (hz : ∀ i a, listen (P.leaf i) (v i) a = if a = signed i (j i) then z i else 0) (ho) :
    I/2 * listen P.out (fire P v) ho = P.coeff j ho * ∏ i, z i := by
  refine (readout h v hv ho).trans ?_
  change (∑ w, P.coeff w ho * ∏ i, listen (P.leaf i) (v i) (signed i (w i))) = _
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [hz]
  intro w _ d
  obtain ⟨i, hi⟩ := Function.ne_iff.mp d
  rw [prod_eq_zero (mem_univ i), mul_zero]
  rw [hz, ite_eq_right]; rwa [signed_eq, signed_signed, eq_comm]

/-! ## Harmonic Einstein on waves in a totally null plane

This calculation works over any commutative ℚ-algebra. Sum waves: mutually
orthogonal null tensor squares. Each rank-one wave has a given frequency
(corresponding to differentiation; includes i), transverse to the
squared covector. The reduced equation again lands in such waves.

In the application, the amplitudes a are each supported at a single
mode (subset) in our Nil ring.
-/

namespace Waves
open ER.Raw hiding T
variable {σ R : Type} [CommRing R] [Algebra ℚ R]
variable [Fintype σ] (a : σ → R) (v p : σ → Four R)

def g := eta + ∑ s, a s • sqr (v s)
def inv := eta - ∑ s, a s • sqr (mv eta (v s))

def dg (i : Fin 4) := ∑ s, (a s * p s i) • sqr (v s)
def ddg (i j : Fin 4) := ∑ s, (a s * p s i * p s j) • sqr (v s)

def W (s t : σ) := bil eta (v s) (p t) • v t - bil eta (v t) (p s) • v s

variable (ho : ∀ s t, bil eta (v s) (v t) = 0) (ht : ∀ s, bil eta (v s) (p s) = 0)
include ho

lemma inverse : IsInv (g a v) (inv a v) := by
  ein_tensor [g, inv, sqr_val, mv, bil] with [eta_inv (R := R), ho]

lemma flat (s) : mv (inv a v) (v s) = mv eta (v s) := by
  ein_tensor [inv, sqr_val, mv, bil] with [ho]

include ht

lemma zero : Raw.lorenz (inv a v) (dg a v p) = 0 := by
  ein_tensor [Raw.lorenz, inv, dg, sqr_val, bil, mv] with [ho, ht]

lemma quadratic_eq :
    quadratic (inv a v) (dg a v p) =
      -(half : R) • (∑ s, ∑ t, (a s * a t * bil eta (v s) (p t) * bil eta (v t) (p s)) •
        symMul (v s) (v t)) := by
  simp only [quadratic, zero a v p ho ht]
  ein_tensor [raiseBoth, gamma, dg, sqr_val, bil, symMul, mv] with [ho, flat a v ho]

lemma equation :
    (Inp.mk (g a v) (dg a v p) (ddg a v p) 0).reduced (inv a v) =
      (∑ s, (a s * quad eta (p s)) • sqr (v s)) -
      (half : R) • ∑ s, ∑ t, (a s * a t) • sqr (W v p s t) := by
  rw [harmonic, quadratic_eq a v p ho ht]
  ein_tensor [wave, ddg, inv, mv, sqr_val, W, quad, bil, symMul]

end Waves

/-! ### Apply Waves on Nil -/

namespace Waves
open ER.Raw hiding T C
open Nil (C)

variable (a : Subs n → ℂ)

def amp (s : Subs n) : Cloud n := Nil.single s (a s)

lemma coeff_mul (x : Cloud n) (c : ℂ) (s) :
    (x * C c).coeff s = x.coeff s * c := by rw [mul_comm, Nil.coeff_C_mul, mul_comm]

lemma single (f : Subs n → ℂ) (s) :
    (∑ t, amp a t * C (f t)).coeff s = a s * f s := by
  simp [coeff_mul, amp]

lemma double (f : Subs n → Subs n → ℂ) (s) :
    (∑ t, ∑ u, amp a t * amp a u * C (f t u)).coeff s =
      ∑ t ∈ s.powerset, a t * a (s \ t) * f t (s \ t) := by
  simp only [Nil.coeff_sum, coeff_mul, amp, Nil.coeff_single_mul, Nil.coeff_single,
    mul_ite, ite_mul, zero_mul, mul_zero]
  rw [← sum_subset (subset_univ s.powerset)]
  · apply sum_congr rfl
    intro t ht
    simp [mem_powerset.mp ht]
  · intro t _ h
    rw [mem_powerset] at h
    simp [h]

def inject (x : V) : Four (Cloud n) := fun i => C (x i)

lemma eta_C : (eta : Ten (Cloud n)) = (fun i => C (eta i)) := by
  apply ext_ten
  intro i j
  change unpack _ _ _ = C (unpack eta i j)
  simp only [unpack_eta]
  split_ifs <;> simp

lemma sqr_C (x : V) : sqr (inject (n := n) x) = fun i => C (sqr x i) := by
  apply ext_ten
  intro i j
  change sqr (inject x) s(i, j) = C (sqr x s(i, j))
  rw [sqr_val, sqr_val, map_mul]; rfl

lemma bil_C (x y : V) : bil eta (inject (n := n) x) (inject y) = C (B x y) := by
  rw [eta_C]
  simp only [inject, B, bil, unpack, map_sum, map_mul]

variable (P : Collision n) (v : Subs n → V)

def ve (s : Subs n) : Four (Cloud n) := inject (v s)
def pe (s : Subs n) : Four (Cloud n) := inject (freq P s)

lemma W_C (s t : Subs n) :
    W (ve v) (pe P) s t = inject (W v (freq P) s t) := by
  simp only [W, ve, pe, bil_C]
  funext i
  simp only [inject, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, B]

lemma g_coeff (s j) :
    (g (amp a) (ve v) j).coeff s =
      (if s = ∅ then eta j else 0) + a s * sqr (v s) j := by
  rw [g, eta_C]
  simp only [ve, sqr_C, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Nil.coeff_add, Nil.coeff_C]
  rw [single]

lemma d_g_coeff (i s j) :
    (d (weights P) i (g (amp a) (ve v) j)).coeff s =
      freq P s i * (a s * sqr (v s) j) := by
  change freq P s i * _ = _
  rw [g_coeff]
  by_cases h : s = ∅
  · subst s; simp [freq]
  rw [ite_eq_right h, zero_add]

lemma inp_g : inp (weights P) (g (amp a) (ve v)) =
    Inp.mk (g (amp a) (ve v)) (dg (amp a) (ve v) (pe P)) (ddg (amp a) (ve v) (pe P)) 0 := by
  unfold inp
  congr 1
  · funext i j
    ext s
    rw [d_g_coeff]
    simp only [dg, ve, pe, sqr_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [inject, mul_assoc, ← map_mul]
    rw [single]; ring
  · funext i k j
    ext s
    change freq P s i * _ = _
    rw [d_g_coeff]
    simp only [ddg, ve, pe, sqr_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [inject, mul_assoc, ← map_mul]
    rw [single]; ring

lemma reduced_coeff (ho : ∀ s t, B (v s) (v t) = 0)
    (ht : ∀ s, B (v s) (freq P s) = 0) (s j) :
    ((inp (weights P) (g (amp a) (ve v))).reduced (inv (amp a) (ve v)) j).coeff s =
      a s * (sym P s * sqr (v s) j) -
      half * ∑ t ∈ s.powerset, a t * a (s \ t) * sqr (W v (freq P) t (s \ t)) j := by
  rw [inp_g, equation]
  · simp only [W_C, quad, ve, pe, sqr_C, bil_C, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Nil.coeff_sub]
    congr 1
    · simp only [mul_assoc, ← map_mul]
      rw [single, sym_freq]
    · have e : (half : Cloud n) = C half := rfl
      rw [e, Nil.coeff_C_mul, double]
  · simp [ve, bil_C, ho]
  · simp [ve, pe, bil_C, ht]

end Waves

/-! ## Scalar recurrence

Choose a pole. Each incident wave is represented by a rank-one tensor on
the common plane. We either put none at the pole (`tail = false`), or put
the negative-frequency ray there. At all modes use Pole.u for
the vector being squared, except at the negative singleton when
on the pole, where we use e.
-/

structure Run (P : Collision n) where
  ok : P.Ok
  hel : Hel
  tail : Bool

namespace Run

variable {P : Collision n} (r : Run P)

/-- Negative leg. -/
def z : Fin n := ⟨n-1, by have := r.ok.arity; omega⟩

lemma sign (i : Fin n) : Far.sign i = if i = r.z then -1 else 1 := by
  simp only [Far.sign, Fin.ext_iff, z]
  have := r.ok.arity
  split_ifs <;> omega

def pole : Pole where
  label := if r.tail then P.leaf r.z else P.out
  ok := by split; exact r.ok.leaf _; exact r.ok.out
  hel := r.hel

/-- The exceptional singleton with pole polarization. -/
abbrev Vip (s : Subs n) := r.tail = true ∧ s = {r.z}

def v (s : Subs n) := if r.Vip s then r.pole.e else r.pole.u (mom P s)

/-- Polarization coordinates, given by momentum coordinates
except that we give the exceptional singleton `A = 1`. -/
def A (s : Subs n) := if r.Vip s then 1 else B r.pole.m (mom P s)
def D (s : Subs n) := B r.pole.e (mom P s)

/-- Bracket of two waves on the plane. -/
def χ (s t : Subs n) : ℂ := r.A s * r.D t - r.D s * r.A t

lemma χ_swap (s t) : r.χ s t = -r.χ t s := by unfold χ; ring

variable {s t : Subs n}

lemma vip_mom (hs : r.Vip s) : mom P s = -r.pole.m := by
  obtain ⟨h, rfl⟩ := hs
  simp [mom_one, leg, r.sign, pole, Pole.m, h]

lemma v_eq (s) : r.v s = r.A s • r.pole.e - r.D s • r.pole.m := by
  unfold v A D
  split
  · rw [r.vip_mom ‹_›, B_neg₂, r.pole.em]; simp
  · rfl

lemma orth (s t) : B (r.v s) (r.v t) = 0 := by
  simp [r.v_eq, B_sub₁, B_smul₁, B_sub₂, B_smul₂,
    r.pole.em, r.pole.ee, r.pole.me, r.pole.mm]

lemma perp (s) : B (r.v s) (mom P s) = 0 := by
  unfold v
  split
  · rw [r.vip_mom ‹_›, B_neg₂, r.pole.em, neg_zero]
  · exact r.pole.u_perp _

lemma perp_freq (s) : B (r.v s) (freq P s) = 0 := by
  rw [freq_eq, B_smul₂, r.perp, mul_zero]

/-- Contraction with the wedge of two polarizations. -/
lemma wedge (s t) (p) :
    B (r.v s) p • r.v t - B (r.v t) p • r.v s =
      r.χ s t • r.pole.u p := by
  funext
  simp only [r.v_eq, B_sub₁, B_smul₁, Pole.u, χ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The cubic vertex closes on our plane polarization. -/
lemma vertex {q} (hm : mom P q = mom P s + mom P t) :
    sqr (Waves.W r.v (freq P) s t) =
      (-(r.χ s t ^ 2)) • sqr (r.pole.u (mom P q)) := by
  have e : Waves.W r.v (freq P) s t = I • r.χ s t • r.pole.u (mom P q) := by
    change B _ _ • _ - B _ _ • _ = _
    rw [← r.wedge, hm, B_add₂, B_add₂, r.perp, r.perp, zero_add, add_zero, freq_eq, freq_eq,
      B_smul₂, B_smul₂, smul_sub, mul_smul, mul_smul]
  rw [e]
  ein_tensor [sqr_val] with [Complex.I_sq]

/-! ### Construct the solution -/

/-- Channel contribution before dividing by the intermediate mass. -/
def term (a : Subs n → ℂ) (s t : Subs n) : ℂ := r.χ s t ^ 2 * a s * a t

def src (a : Subs n → ℂ) (s : Subs n) : ℂ :=
  half * ∑ t ∈ s.powerset, r.term a t (s \ t)

def mass (P : Collision n) (s : Subs n) : ℂ := -sym P s

/-- Amplitudes: unit on inputs, source divided by mass at intermediate modes.
At the full mode mass is zero, so with this convention the amplitude is zero. -/
def a (s : Subs n) : ℂ :=
  if 2 ≤ s.card then
    r.src (fun t => if _ : t ⊂ s then a t else 0) s / mass P s
  else if s = ∅ then 0 else 1
termination_by s.card
decreasing_by exact card_lt_card ‹_›

lemma a_empty : r.a ∅ = 0 := by rw [a]; simp
lemma a_one (i) : r.a {i} = 1 := by rw [a]; simp

def source := r.src r.a

lemma many (hs : 2 ≤ s.card) : r.a s = r.source s / mass P s := by
  rw [a, ite_eq_left hs]
  unfold source src
  congr 2
  apply sum_congr rfl
  intro t ht
  have h := mem_powerset.mp ht
  rcases t.eq_empty_or_nonempty with rfl | hn
  · simp [term, r.a_empty]
  rcases h.eq_or_ssubset with rfl | lt
  · simp [term, r.a_empty]
  simp only [term, dite_eq_left lt, dite_eq_left (sdiff_ssubset h hn)]

lemma balance (s) :
    r.a s * sym P s + r.source s = if s = univ then r.source s else 0 := by
  split
  · subst s; rw [sym_full r.ok, mul_zero, zero_add]
  rename_i h
  rcases proper_cases (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h⟩) with
    rfl | ⟨i, rfl⟩ | m
  · simp [r.a_empty, source, src, term]
  · rw [sym_one r.ok, mul_zero, zero_add, source, src, ← insert_empty_eq,
      sum_powerset_insert (by simp)]
    simp [term, r.a_empty]
  · rw [r.many m.1, mass, div_neg, neg_mul, div_mul_cancel₀ _ (sym_ne r.ok m), neg_add_cancel]

lemma join (s j) :
    half * (∑ t ∈ s.powerset, r.a t * r.a (s \ t) * sqr (Waves.W r.v (freq P) t (s \ t)) j) =
      r.source s * (-(sqr (r.pole.u (mom P s)) j)) := by
  rw [source, src, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl (fun t ht => ?_)
  rw [r.vertex (q := s), Pi.smul_apply, smul_eq_mul, term]
  · ring
  · rw [← mom_union P disjoint_sdiff, union_sdiff_of_subset (mem_powerset.mp ht)]

def inputs (i) := sqr (r.v {i})

lemma fire_eq :
    fire P r.inputs = r.source univ • sqr (r.pole.u (k P.out)) := by
  refine fire_eq_of_reduced r.ok (Waves.g (Waves.amp r.a) (Waves.ve r.v))
    (Waves.inv (Waves.amp r.a) (Waves.ve r.v)) _ _ ?_ ?_ ?_ ?_
  · intro j; simp [Waves.g_coeff, r.a_empty]
  · intro i j; simp [Waves.g_coeff, r.a_one, inputs]
  · exact Waves.inverse _ _ (by simp [Waves.ve, Waves.bil_C, r.orth])
  intro s j
  have eq : sym P s * sqr (r.v s) j = sym P s * sqr (r.pole.u (mom P s)) j := by
    unfold v
    split
    · rename_i h; rw [h.2, sym_one r.ok, zero_mul, zero_mul]
    · rfl
  rw [Waves.reduced_coeff _ _ _ r.orth r.perp_freq, r.join, eq, mul_neg, sub_neg_eq_add,
    ← mul_assoc, ← add_mul, r.balance]
  split
  · subst s; rw [mom_full r.ok]; rfl
  · rw [zero_mul]

/-! ### Helicity rule -/

lemma vip_label {i} (h : r.Vip {i}) : P.leaf i = r.pole.label := by
  simp [pole, h.1, singleton_inj.mp h.2]

lemma native_dir {i} (h : ¬r.Vip {i}) : r.pole.label.dir ≠ (P.leaf i).dir := by
  simp only [pole]
  split
  · intro e
    have q : r.z = i := r.ok.inj e
    exact h ⟨‹_›, by rw [q]⟩
  exact Ne.symm (r.ok.sep i)

lemma native_input {i} (h : ¬r.Vip {i}) :
    r.inputs i = sqr (r.pole.u (k (P.leaf i))) := by
  rw [inputs, v, ite_eq_right h, mom_one, leg, r.sign]
  split
  · rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, r.pole.u_neg]
    ein_tensor [sqr_val]
  · rw [Int.cast_one, one_smul]

lemma physical : Physical P r.inputs := by
  intro i
  have q := r.perp {i}
  rw [mom_one, leg, B_smul₂] at q
  exact sqr_lorenz (r.orth ..) ((mul_eq_zero.mp q).resolve_left (sign_ne i))

/-- Input polarization amplitude. -/
def zeta (i : Fin n) : ℂ := if r.Vip {i} then 1 else r.pole.α (P.leaf i)

lemma zeta_ne (i) : r.zeta i ≠ 0 := by
  unfold zeta
  split
  · exact one_ne_zero
  exact r.pole.α_ne (r.ok.leaf i) (r.native_dir ‹_›)

/-- Positive-sheet input helicities. -/
def heads (i : Fin n) : Hel := if r.tail then r.hel else signed i r.hel

lemma listen_input (i j) :
    listen (P.leaf i) (r.inputs i) j = if j = signed i (r.heads i) then r.zeta i else 0 := by
  by_cases h : r.Vip {i}
  · have s : signed i (r.heads i) = r.pole.hel.flip := by
      rw [heads, ite_eq_left h.1, signed, r.sign, ite_eq_left (singleton_inj.mp h.2), ite_eq_left (by decide)]
      rfl
    rw [inputs, v, ite_eq_left h, s, zeta, ite_eq_left h, r.vip_label h, r.pole.e_listen]
  · have s : signed i (r.heads i) = r.pole.hel := by
      rw [heads]
      split
      · have d : i ≠ r.z := fun e => h ⟨‹_›, by rw [e]⟩
        rw [signed, r.sign, ite_eq_right d, ite_eq_right (by decide)]
        rfl
      · rw [signed_signed]; rfl
    rw [r.native_input h, s, zeta, ite_eq_right h, r.pole.u_listen (r.ok.leaf i)]

lemma prod_ne : (∏ i, r.zeta i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => r.zeta_ne i)

/-- Read off the helicity coefficient from the scalar result in this gauge. -/
lemma master (j) :
    P.coeff r.heads j =
      I/2 * (r.source univ * (if j = r.hel then r.pole.α P.out else 0)) / ∏ i, r.zeta i := by
  rw [eq_div_iff r.prod_ne, ← pure_readout r.ok r.physical r.zeta r.heads r.listen_input j,
    r.fire_eq, map_smul, Pi.smul_apply, smul_eq_mul, r.pole.u_listen r.ok.out]
  rfl

lemma heads_tail (h : r.tail = true) : r.heads = fun _ => r.hel := funext fun _ => ite_eq_left h

lemma flip (h : r.tail = true) : P.coeff (fun _ => r.hel) r.hel.flip = 0 := by
  rw [← r.heads_tail h, r.master, ite_eq_right (flip_ne _), mul_zero, mul_zero, zero_div]

lemma zero (h : r.tail = false) (j) :
    P.coeff (fun i => signed i r.hel) j = 0 := by
  have e : r.pole.label = P.out := by simp [pole, h]
  have ea : r.pole.α P.out = 0 := by
    apply norm_eq_zero.mp
    rw [r.pole.norm_α r.ok.out, Pole.m, e, null r.ok.out]; simp
  have f : r.heads = fun i => signed i r.hel := by funext; simp [heads, h]
  rw [← f, r.master, ea, ite_self, mul_zero, mul_zero, zero_div]

end Run

/-! ## Evaluating the recursion -/

namespace Run

variable {P : Collision n} (r : Run P) {s : Subs n} {i j l : Fin n}

def splits (s : Subs n) (f : Subs n → Subs n → ℂ) :=
  ∑ t ∈ s.powerset, f t (s \ t)

lemma splits_insert (h : i ∉ s) (f : Subs n → Subs n → ℂ) :
    splits (insert i s) f =
      splits s (fun t u => f t (insert i u)) +
      splits s (fun t u => f (insert i t) u) := by
  unfold splits
  rw [sum_powerset_insert h]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [insert_sdiff_of_notMem _ (fun e => h ((mem_powerset.mp ht) e))]
  · refine sum_congr rfl fun t _ => ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem h]

lemma splits_one (i : Fin n) (f) :
    splits {i} f = f ∅ {i} + f {i} ∅ := by
  rw [← insert_empty_eq, splits_insert (by simp)]
  simp [splits]

lemma splits_swap (s : Subs n) (f g) (h : ∀ t u, f t u = g u t) :
    splits s f = splits s g := by
  have m (t) (_ : t ∈ s.powerset) : s \ t ∈ s.powerset := mem_powerset.mpr sdiff_subset
  have d (t) (ht : t ∈ s.powerset) : s \ (s \ t) = t :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  apply sum_nbij' (fun t => s \ t) (fun t => s \ t) m m d d
  intro t ht; rw [h, d t ht]

lemma term_swap (s t) : r.term r.a s t = r.term r.a t s := by
  rw [term, r.χ_swap, term]; ring

lemma source_insert (h : i ∉ s) :
    r.source (insert i s) = splits s (fun t u => r.term r.a t (insert i u)) := by
  change half * splits (insert i s) (r.term r.a) = _
  rw [splits_insert h, splits_swap s (fun t u => r.term r.a (insert i t) u)
    (fun t u => r.term r.a t (insert i u)) (fun _ _ => r.term_swap ..), mul_add,
    ← add_mul, half_add_half, one_mul]

lemma term_zero (t) : r.term r.a ∅ t = 0 := by simp [term, r.a_empty]

lemma pair (d : i ≠ j) : r.a {i, j} = r.χ {i} {j} ^ 2 / mass P {i, j} := by
  rw [r.many (by simp [d]), r.source_insert (by simpa using d), splits_one,
    r.term_zero, zero_add, r.term_swap]
  simp [term, r.a_one]

lemma triple (d : i ≠ j) (e : i ≠ l) (f : j ≠ l) :
    r.source {i, j, l} =
      r.χ {i} {j, l} ^ 2 * r.a {j, l} +
      r.χ {j} {i, l} ^ 2 * r.a {i, l} +
      r.χ {l} {i, j} ^ 2 * r.a {i, j} := by
  rw [r.source_insert (by simp [d, e]), splits_insert (by simpa using f)]
  simp only [splits_one, insert_empty_eq, r.term_zero]
  rw [r.term_swap {j, l}]
  simp only [term, r.a_one, mul_one]
  abel

lemma triple_a (d : i ≠ j) (e : i ≠ l) (f : j ≠ l) :
    r.a {i, j, l} = r.source {i, j, l} / mass P {i, j, l} :=
  r.many (by simp [d, e, f])

lemma mass_mom (P : Collision n) (s) : mass P s = B (mom P s) (mom P s) := by
  rw [mass, sym_mom, neg_neg]

end Run

/-! ## Cubic: exact absolute value

At resonance the three-leg source expression simplifies. In terms
of Minkowski pairings with m (momentum at the negative-frequency leg,
taken unsigned) the final answer has absolute value

   |m·out|³ / (|m·p| |m·q|).
-/

section
open Run

/-- Scalar source simplification with longitudinal momenta x, y, z,
transverse d, e, bracket c. -/
lemma cubic_scalar {x y z d e c src : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hz' : z = x+y) (hc : c = x*e - d*y)
    (hc' : ‖c‖^2 = ‖x‖ * ‖y‖ * ‖2*z‖)
    (h : src =
      (d+e)^2 * (c^2 / (2*z)) +
      c^2 * (e^2 / (2 * -y)) +
      (-c)^2 * (d^2 / (2 * -x))) :
    ‖src‖ = 2 * ‖x‖ * ‖y‖ * ‖z‖ := by
  have q : src = -(c ^ 4 / (2*x*y*z)) := by
    rw [h]
    field_simp
    rw [hz', hc]
    ring
  rw [q, norm_neg, norm_div, norm_pow, show 4 = 2*2 from rfl, pow_mul, hc']
  simp only [norm_mul, Complex.norm_ofNat]
  have hx' := norm_ne_zero_iff.mpr hx
  have hy' := norm_ne_zero_iff.mpr hy
  have hz'' := norm_ne_zero_iff.mpr hz
  field_simp

variable {P : Collision 3} (h : P.Ok) (i : Hel)

local notation "r" => Run.mk h i true
local notation "p" => k (P.leaf 0)
local notation "q" => k (P.leaf 1)
local notation "m" => Pole.m (Run.pole r)
local notation "k₀" => k P.out

lemma cubic_x : B m p ≠ 0 := leg_ne (i := some 2) (j := some 0) h (by decide)
lemma cubic_y : B m q ≠ 0 := leg_ne (i := some 2) (j := some 1) h (by decide)
lemma cubic_z : B m k₀ ≠ 0 := leg_ne (i := some 2) (j := none) h (by decide)

lemma cubic_source :
    ‖(r).source univ‖ = 2 * ‖B m p‖ * ‖B m q‖ * ‖B m k₀‖ := by
  have l0 : leg P 0 = p := by simp [leg, Far.sign]
  have l1 : leg P 1 = q := by simp [leg, Far.sign]
  have l2 : leg P 2 = -m := by
    change _ = -k (P.leaf 2)
    simp [leg, Far.sign]
  have res : p + q = m + k₀ := by
    rw [← mom_full h, mom, Fin.sum_univ_three, l0, l1, l2]
    abel
  have pair : B p q = B m k₀ := by
    have t : B (p+q) (p+q) = B (m+k₀) (m+k₀) := by rw [res]
    simp only [B_add₁, B_add₂, null (h.leaf _), (r).pole.mm, null h.out,
      B_comm q p, B_comm k₀ m] at t
    linear_combination t/2
  refine cubic_scalar (d := B (r).pole.e p) (e := B (r).pole.e q)
    (cubic_x h i) (cubic_y h i) (cubic_z h i) ?_ rfl ?_ ?_
  · rw [← B_add₂, res, B_add₂, (r).pole.mm, zero_add]
  · simpa only [Pole.u, B_sub₁, B_smul₁, pair] using
      (r).pole.norm_skew (h.leaf 0) (h.leaf 1)
  · rw [show univ = ({2, 0, 1} : Subs 3) by decide]
    simp (disch := decide) only [triple, Run.pair, mass, sym_pair h, χ, A, D, Vip,
      show (r).z = 2 from rfl, mom, sum_pair, sum_singleton,
      l0, l1, l2, pair, neg_neg, ite_eq_left, ite_eq_right, B_neg₁, B_neg₂, B_add₂, (r).pole.mm, (r).pole.em]
    ring

include h in
lemma cubic_formula :
    ‖P.coeff (fun _ => i) i‖ =
      ‖B (k (P.leaf 2)) k₀‖ ^ 3 / (‖B (k (P.leaf 2)) p‖ * ‖B (k (P.leaf 2)) q‖) := by
  change ‖P.coeff (r).heads (r).hel‖ = ‖B m k₀‖ ^ 3 / (‖B m p‖ * ‖B m q‖)
  rw [(r).master, ite_eq_left rfl, norm_div, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
    norm_mul, cubic_source, (r).pole.norm_α h.out, Fin.prod_univ_three]
  simp (disch := decide) only [zeta, Vip, show (r).z = 2 from rfl,
    ite_eq_left, ite_eq_right, mul_one, norm_mul, (r).pole.norm_α (h.leaf _)]
  have hx := norm_ne_zero_iff.mpr (cubic_x h i)
  have hy := norm_ne_zero_iff.mpr (cubic_y h i)
  field_simp

end

/-! ## Quartic example

Take pole at the north pole and an axial out leg heading south. The
other three inputs point in the equatorial plane.
-/

namespace Example

def equator (x y f : ℝ) : Label := ⟨![x, y, 0], f, ![-y, x, 0], ![0, 0, 1]⟩
def axis (z : ℝ) : Label := ⟨![0, 0, z], 8, ![1, 0, 0], ![0, z, 0]⟩

def P : Collision 4 :=
  ⟨![equator (-1) 0 6, equator (3/5) (4/5) 5, equator (3/5) (-4/5) 5, axis 1], axis (-1)⟩

lemma equator_ok {x y f} (hf : 0 < f) (h : x^2 + y^2 = 1) : (equator x y f).Ok := by
  refine ⟨hf, ?_, ?_⟩
  · simp [funext_iff, Fin.forall_fin_succ, Mat.mm, Mat.tp, Mat.one, Fin.sum_univ_succ,
      Label.rows, equator]
    grind
  · simp [Mat.det, Mat.toMatrix, Label.rows, equator, Matrix.det_fin_three]
    grind

lemma axis_ok {z} (h : z^2 = 1) : (axis z).Ok := by
  refine ⟨by norm_num [axis], ?_, ?_⟩
  · simp [funext_iff, Fin.forall_fin_succ, Mat.mm, Mat.tp, Mat.one, Fin.sum_univ_succ,
      Label.rows, axis, ← pow_two, h]
  · simp [Mat.det, Mat.toMatrix, Label.rows, axis, Matrix.det_fin_three, ← pow_two, h]

lemma ok : P.Ok where
  arity := Or.inr rfl
  leaf i := by
    fin_cases i
    · exact equator_ok (by norm_num) (by norm_num)
    · exact equator_ok (by norm_num) (by norm_num)
    · exact equator_ok (by norm_num) (by norm_num)
    · exact axis_ok (by norm_num)
  out := axis_ok (by norm_num)
  inj := by
    have uniq : Function.Injective (fun i => (P.leaf i).dir 0 + (P.leaf i).dir 1) := by
      norm_num [Function.Injective, Fin.forall_fin_succ, P, equator, axis]
    exact fun _ _ h => uniq (congrArg (fun v => v 0 + v 1) h)
  sep := by
    norm_num [Fin.forall_fin_succ, P, equator, axis, Ne, funext_iff, Matrix.cons_val_two]
  resonance := by
    norm_num [funext_iff, Fin.forall_fin_succ, Fin.sum_univ_succ,
      P, equator, axis, Label.cov, X.cons, Far.sign]

open Run
variable (h : Hel)
local notation "r" => Run.mk ok h true

lemma legs : leg P =
    ![![-6, -6, 0, 0], ![-5, 3, 4, 0], ![-5, 3, -4, 0], ![8, 0, 0, -8]] := by
  norm_num [funext_iff, Fin.forall_fin_succ, leg, Far.sign, k, up,
    P, equator, axis, Label.cov, X.cons, Matrix.cons_val_two]

lemma pole_m : (r).pole.m = ![-8, 0, 0, 8] := by
  change k (axis 1) = _
  simp [funext_iff, Fin.forall_fin_succ, k, up, axis, Label.cov, X.cons]

lemma pole_e : (r).pole.e = ![0, 1, -ι h, 0] := by
  change circ (axis 1) h.flip = _
  simp [funext_iff, Fin.forall_fin_succ, circ, ι_flip, frame_zero, frame_one, up, axis, X.cons]

lemma B4 (x y) : B x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [B_dot, dotProduct, mv_eta, Fin.sum_univ_four]

lemma value : (r).source univ = 2516582400 := by
  -- Expand the recursion.
  rw [show univ = ({0, 1, 2, 3} : Subs 4) by decide, (r).source_insert (by decide)]
  simp (disch := decide) only [splits_insert, splits_one, insert_empty_eq, term_zero]
  simp (disch := decide) only [term, a_one, triple_a, triple, pair]
  -- Plug in the momenta.
  simp (disch := decide) only [χ, A, D, Vip,
    show (r).z = 3 from rfl, ite_eq_left, ite_eq_right, mass_mom, mom, sum_insert,
    sum_singleton, legs, pole_m, pole_e]
  simp only [B4, Pi.add_apply, Matrix.cons_val]
  ring_nf
  have := ι_sq h
  grind

lemma nonzero : P.coeff (fun _ => h) h ≠ 0 := by
  change P.coeff (r).heads (r).hel ≠ 0
  rw [(r).master, ite_eq_left rfl, value]
  have nz := (r).pole.α_ne ok.out (ok.sep 3)
  exact div_ne_zero (mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
    (mul_ne_zero (by norm_num) nz)) (r).prod_ne

end Example

end Plane.Proof
end

-- end internal

/-! ## API -/

public section

variable {K : Scale}

namespace Collision

open Plane.Proof -- internal

variable {n : ℕ}

theorem Ok.coeff_continuous {P : Collision n} (h : P.Ok) :
    ContinuousAt Collision.coeff P := /-impl-/
  Plane.Proof.coeff_continuous h

/-- Opposite helicity output vanishes for pure input. -/
theorem Ok.coeff_flip {P : Collision n} (h : P.Ok) (i : Hel) :
    P.coeff (fun _ => i) i.flip = 0 := /-impl-/
  (Run.mk h i true).flip rfl

/-- Opposite input on the negative leg annihilates both outputs. -/
theorem Ok.coeff_zero {P : Collision n} (h : P.Ok) (i j : Hel) :
    P.coeff (fun k => if Far.sign k < 0 then i.flip else i) j = 0 := /-impl-/
  (Run.mk h i false).zero rfl j

theorem Ok.coeff_cubic {P : Collision 3} (h : P.Ok) (i : Hel) :
    P.coeff (fun _ => i) i ≠ 0 := /-impl-/ by
  rw [← norm_ne_zero_iff, cubic_formula h]
  exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (cubic_z h i)))
    (mul_ne_zero (norm_ne_zero_iff.mpr (cubic_x h i)) (norm_ne_zero_iff.mpr (cubic_y h i)))

theorem exists_quartic : ∃ P : Collision 4, P.Ok ∧
    ∀ i : Hel, P.coeff (fun _ => i) i ≠ 0 := /-impl-/
  ⟨_, Example.ok, Example.nonzero⟩

theorem Reg.coeff_bd {P : ℋ (Collision n)} (h : Collision.Reg K P) :
    K.Bd 0 P.coeff := /-impl-/
  Plane.Proof.bd_coeff h

theorem Reg.coeff_cubic_mag {P : ℋ (Collision 3)} (h : Collision.Reg K P)
    (i : ℋ Hel) : K.Mag 0 (P.coeff (fun _ => i) i) := /-impl-/ by
  apply Scale.Mag.of_norm
  have pair {j} (d : some (2 : Fin 3) ≠ j) := (leg_mag h d).norm
  have m := ((pair (j := none) (by decide)).pow 3).div
    ((pair (j := some 0) (by decide)).mul (pair (j := some 1) (by decide)))
  simp only [zero_mul, add_zero, sub_self] at m
  exact m.congr (h.ok.mono fun g => (cubic_formula g i).symm)

end Collision

/-! ## Wire coefficients -/

namespace Tx

theorem coeff_flip (m : Tx) (i : Hel) :
    m.coeff i.flip = star (m.coeff i) := /-impl-/ by
  cases i <;> simp [Hel.flip, Tx.coeff]

theorem Ok.coeff_continuous {m : Tx} (h : m.Ok) : ContinuousAt Tx.coeff m := /-impl-/ by
  have r (i) : Continuous (fun m : Tx => m.R i 0) :=
    (continuous_apply 0).comp ((continuous_apply i).comp Tx.continuous_R)
  have z : ContinuousAt (fun m : Tx => Complex.mk (m.R 0 0) (m.R 1 0)) m := by
    simp only [Complex.mk_eq_add_mul_I]
    exact ((Complex.continuous_ofReal.comp (r 0)).add
      ((Complex.continuous_ofReal.comp (r 1)).mul continuous_const)).continuousAt
  refine continuousAt_pi.mpr (fun i => ?_)
  simp only [Tx.coeff]
  apply ContinuousAt.div
  · apply ContinuousAt.pow
    split
    · exact z
    · exact z.star
  · exact (Complex.continuous_ofReal.comp
      (Mat.smooth_det.continuous.comp Tx.continuous_A).sqrt).continuousAt
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.2.1).ne'

theorem Ok.norm_coeff {m : Tx} (h : m.Ok) (i : Hel) :
    ‖m.coeff i‖ = (Real.sqrt m.A.det)⁻¹ := /-impl-/ by
  have z : ‖Complex.mk (m.R 0 0) (m.R 1 0)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa only [dotProduct, Fin.sum_univ_two, ite_true, Mat.tp] using h.2.2.tp.row_dot 0 0
  rw [Tx.coeff]
  split <;> simp [z, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem Ok.coeff_ne {m : Tx} (h : m.Ok) (i : Hel) : m.coeff i ≠ 0 := /-impl-/ by
  rw [← norm_ne_zero_iff, h.norm_coeff]
  exact inv_ne_zero (Real.sqrt_pos.mpr h.2.1).ne'

-- begin internal

private lemma mag_of_square {z : ℋ ℝ} (hz : K.Mag 0 (z^2)) : K.Mag 0 z := by
  constructor
  · intro c hc
    evt [hz.1 (c+c) (by linarith)] with h
    rw [norm_pow, Real.rpow_add K.pos, ← pow_two] at h
    exact le_of_sq_le_sq h (Real.rpow_nonneg K.pos.le _)
  · intro c hc
    evt [hz.2 (c+c) (by linarith)] with h
    rw [norm_pow, Real.rpow_add K.pos, ← pow_two] at h
    exact le_of_sq_le_sq h (norm_nonneg _)

-- end internal

theorem Reg.coeff_mag {m : ℋ Tx} (h : Tx.Reg K m) (i : ℋ Hel) :
    K.Mag 0 (m.coeff i) := /-impl-/ by
  apply Scale.Mag.of_norm
  apply mag_of_square
  have d : K.Mag 0 m.A.det := ⟨by simpa using h.linear.det, h.det⟩
  have e := d.inv
  rw [neg_zero] at e
  apply e.congr
  evt [h.ok] with g
  rw [g.norm_coeff, inv_pow, Real.sq_sqrt g.2.1.le]

end Tx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
