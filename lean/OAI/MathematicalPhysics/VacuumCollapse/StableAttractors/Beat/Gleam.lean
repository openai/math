module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Optics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Shear pairing for two plane waves

Algebraic part of Beat nonvanishing ([V] J4.3 with a different
argument).

* `bochner_depth`: Suppose in a vacuum spacetime made of interacting
  plane waves we have a closed nearly null covector, with norm defect
  purely in the mixed slot. Then Bochner (or Raychaudhuri) involves
  the transport term, carrying a factor of the resonant frequency
  (`joint k ⬝ᵥ ℓ`), and a pairing of shears from the singles — and these
  give the defect. The shears are completely explicit in the single
  amplitudes, and gauge invariant.
* `gleam_mark`: choice of probe polarizations with nonzero shear pairing.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing

open Diff
open scoped Quick

variable {R : Type} [CommRing R] [Algebra ℚ R]

local notation "half" => algebraMap ℚ R (1/2)

/-! ## Polarization algebra -/

/-- Scaled shear symbol. Project metric amplitude `b` to be
transverse to ray vector `l`, along the gauge directions
`polar k ·`. We include a power of the incidence factor (`k ⬝ᵥ l`)
to make this polynomial. -/
def sheen (l k : V4 R) (b : M4 R) (i j : i4) :=
  (k ⬝ᵥ l)^2 * b i j - (k ⬝ᵥ l) * polar k (mv b l) i j + bil b l l * k i * k j

theorem sheen_add_polar (l k v : V4 R) (b : M4 R) :
    sheen l k (b + polar k v) = sheen l k b := by
  funext i j
  simp only [sheen, polar, mv, bil, dotProduct, Pi.add_apply]
  tens_ring

theorem sheen_transverse (l k : V4 R) (b : M4 R) :
    mv (sheen l k b) l = 0 := by
  funext i
  simp only [mv, sheen, dotProduct, polar, bil, Pi.zero_apply]
  tens_ring

theorem sheen_scale {l : V4 R} {b : M4 R} (h : mv b l = 0) (k : V4 R) :
    sheen l k b = (k ⬝ᵥ l)^2 • b := by
  have z : bil b l l = 0 := by
    have t (i) : mv b l i = 0 := congrFun h i
    unfold mv at t; unfold bil; tens_ring [t]
  funext i j
  simp [sheen, polar, h, z]

/-- Scaled shear pairing. -/
def gleam (u : M4 R) (l : V4 R) (k : Bool → V4 R) (b : Bool → M4 R) :=
  pair u (sheen l (k false) (b false)) (sheen l (k true) (b true))

/-- Normalizing factor in the beat identity. Nonvanishing in
our application. -/
def ballast (u : M4 R) (l : V4 R) (k : Bool → V4 R) :=
  2 * (k false ⬝ᵥ l) * (k true ⬝ᵥ l) * bil u (joint k) (joint k) * l 0

/-! ### Marking the probes

To obtain nonvanishing pairing we use common raw material (`foil`)
for the two amplitudes. With `q` the null covector and `r` a resonant
frequency (transverse to the listening ray), this is a trace-reversed
square, satisfying the Lorenz constraint at `q`. We project it, along the
gauge directions at `q`, to be transverse to each probe ray. Up to
a scalar it gives an amplitude suitable *also* for that probe (and
transverse to the listening ray).
-/

/-- Seed of the two polarizations. -/
def foil (m : GPair R) (k : V4 R) (i j : i4) :=
  k i * k j - half * bil m.u k k * m.g i j

/-- Probe polarization for frequency `k`. -/
def mark (m : GPair R) (q r k : V4 R) := sheen (m.sharp k) q (foil m r)

section
variable {m : GPair R} {q r : V4 R} (n : q ⬝ᵥ m.sharp q = 0) (res : r ⬝ᵥ m.sharp q = 0)
  (k : V4 R)

private theorem foil_sym (m : GPair R) (r) : Symm (foil m r) := by
  intro i j
  unfold foil
  tens_ring [m.pair.symm]

theorem mark_sym (m : GPair R) (q r k) : Symm (mark m q r k) := by
  intro i j
  unfold mark sheen polar
  tens_ring [foil_sym m r]

include res in
private theorem foil_contract (j) :
    ∑ a, m.sharp q a * foil m r a j = -(half * bil m.u r r) * q j := by
  have t (i) := congrFun (m.flat_sharp q) i
  unfold GPair.flat mv at t
  unfold dotProduct at res
  unfold foil
  tens_ring [m.pair.symm, t, res]

include n res

theorem mark_rest : mv (mark m q r k) (m.sharp q) = 0 := by
  funext i
  change _ = 0
  unfold mark sheen polar mv dotProduct
  unfold dotProduct at n
  tens_ring [foil_sym m r, n, foil_contract res]

theorem mark_trace : trace m.u (mark m q r k) = 0 := by
  have t (i) : ∑ a, m.u i a * q a = m.sharp q i := rfl
  have tr : trace m.u (foil m r) = -bil m.u r r := by
    unfold trace foil bil
    tens_ring [m.pair.symm_inv, m.pair.mul]
  unfold trace at tr
  unfold dotProduct at n
  unfold trace mark sheen polar mv dotProduct
  tens_ring [m.pair.symm_inv, t, tr, n, foil_contract res]

theorem mark_lor : lor m k (mark m q r k) = 0 := by
  have t (i) : mv (mark m q r k) (m.sharp k) i = 0 := congrFun (sheen_transverse ..) i
  unfold mv at t
  funext i
  change _ = 0
  rw [lor, mark_trace n res]
  tens_ring [mark_sym m q r k, t]

omit n res in
private theorem pair_mark_aux {B : M4 R} (sym : Symm B)
    (rest : mv B (m.sharp q) = 0) (t : trace m.u B = 0) :
    pair m.u (mark m q r k) B =
      (q ⬝ᵥ m.sharp k)^2 * bil B (m.sharp r) (m.sharp r) := by
  have z (i) : mv B (m.sharp q) i = 0 := congrFun rest i
  unfold trace at t; unfold GPair.sharp mv at z
  unfold pair mark sheen polar foil
  conv_rhs => rhs; unfold GPair.sharp mv bil
  tens_ring [m.pair.symm_inv, m.pair.mul, sym, z, t]

theorem pair_mark (j : V4 R) :
    pair m.u (mark m q r k) (mark m q r j) =
      (k ⬝ᵥ m.sharp q)^2 * (j ⬝ᵥ m.sharp q)^2 * half * (bil m.u r r)^2 := by
  have sym (k) : q ⬝ᵥ m.sharp k = k ⬝ᵥ m.sharp q := by
    unfold dotProduct GPair.sharp mv
    tens_ring [m.pair.symm_inv]
  have z := (sym r).trans res
  have d : r ⬝ᵥ m.sharp r = bil m.u r r := by
    unfold dotProduct GPair.sharp mv bil; tens_ring
  have t (i) := congrFun (m.flat_sharp r) i
  unfold GPair.flat mv at t
  have b : bil (mark m q r j) (m.sharp r) (m.sharp r) =
      (q ⬝ᵥ m.sharp j)^2 * half * (bil m.u r r)^2 := by
    unfold dotProduct at z d
    conv_lhs => unfold bil mark sheen polar foil
    tens_ring [z, d, t]
  rw [pair_mark_aux _ (mark_sym m q r j) (mark_rest n res j) (mark_trace n res j), b, sym, sym]
  tens_ring

end

theorem pair_smul (u a b : M4 R) (x y : R) :
    pair u (x • a) (y • b) = x * y * pair u a b := by
  simp only [pair, Pi.smul_apply, smul_eq_mul]
  tens_ring

/-- Value explaining nonvanishing. -/
theorem gleam_mark {m : GPair R} {q r : V4 R} (n : q ⬝ᵥ m.sharp q = 0)
    (res : r ⬝ᵥ m.sharp q = 0) (k : Bool → V4 R) :
    gleam m.u (m.sharp q) k (fun c => mark m q r (k c)) =
      (k false ⬝ᵥ m.sharp q)^4 * (k true ⬝ᵥ m.sharp q)^4 * half * (bil m.u r r)^2 := by
  rw [gleam, sheen_scale (mark_rest n res _), sheen_scale (mark_rest n res _),
    pair_smul, pair_mark n res]
  tens_ring

/-! ## Bochner calculation -/

section
variable {k : Bool → V4 R} {m : GPair (Jet R)}

/-- Metric singles. -/
def slot (m : GPair (Jet R)) (c : Bool) : M4 R := mmap (js c) m.g

variable {ω : V4 (Jet R)} {ℓ : V4 R} (vl : (m.map jb).sharp (vmap jb ω) = ℓ)

include vl in
private theorem js_norm (c : Bool) :
    js c (bil m.u ω ω) = 2 * (ℓ ⬝ᵥ vmap (js c) ω) - bil (slot m c) ℓ ℓ := by
  have e : jslice c (bil m.u ω ω) = bil (m.map (jslice c)).u
      (vmap (jslice c) ω) (vmap (jslice c) ω) :=
    (hom_still (jslice (R := R) c)).pass.bil (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  subst ℓ
  rw [← jslice_snd, e, norm_snd]
  cases c <;> rfl

private theorem jb_nabla (i j) :
    jb ((plane k).nabla1 m.g m.u ω i j) = 0 := by
  simp [nabla1, jb_christ_plane]

include vl in
private theorem js_nabla (c : Bool) (i j) :
    2 * js c ((plane k).nabla1 m.g m.u ω i j) =
      2 * k c i * js c (ω j) + (k c ⬝ᵥ ℓ) * slot m c i j -
        polar (k c) (mv (slot m c) ℓ) i j := by
  have u (i j) := congrArg jb (m.pair.symm_inv i j)
  have ha : js c (algebraMap ℚ (Jet R) (1/2)) = 0 := by cases c <;> rfl
  subst ℓ
  simp only [nabla1, map_sub, js_plane, map_sum, js_mul, jb_christ_plane, zero_mul, zero_add, vmap,
    dotProduct, polar, mv, GPair.sharp, GPair.map_u, mmap, slot]
  simp only [christ, map_sum, js_mul, map_sub, map_add, js_plane, jb_plane, ha,
    mul_zero, RingHom.map_rat_algebraMap]
  tens_ring [u]

include vl in
-- The connection in the Bochner shear is precisely what we want
-- to read off; the first variation of nullity takes care of the
-- (double longitudinal) first term of `js_nabla`.
private theorem sheen_eq {s : Bool → R}
    (ws : ∀ c i, js c (ω i) = -(s c * k c i))
    {a : R} (n : bil m.u ω ω = pop a)
    (c : Bool) :
    sheen ℓ (k c) (slot m c) =
      (2 * (k c ⬝ᵥ ℓ)) • mmap (js c) ((plane k).nabla1 m.g m.u ω) := by
  have j := js_norm vl c
  simp only [n, js_pop, vmap, dotProduct, ws] at j
  funext i j'
  simp only [sheen, Pi.smul_apply, smul_eq_mul, mmap]
  have d := js_nabla (k := k) vl c i j'
  rw [ws] at d
  unfold dotProduct at d ⊢
  tens_ring [j, d]

private theorem pair_pop {b : M4 (Jet R)} (z : ∀ i j, jb (b i j) = 0) :
    pair m.u b b =
      pop (2 * pair (m.map jb).u (mmap (js false) b) (mmap (js true) b)) := by
  have g (i j a c) : b i j * b a c =
      pop (js true (b i j) * js false (b a c) + js false (b i j) * js true (b a c)) := by
    apply jet_ext <;>
      simp only [RingHom.map_mul, z, js_mul, jc_mul, jb_pop, js_pop, jc_pop,
        zero_mul, mul_zero, zero_add, add_zero, implies_true]
  simp only [pair, mul_assoc, g, mul_pop, ← map_sum, mmap, GPair.map_u]
  congr 1
  tens_ring [fun i j => congrArg jb (m.pair.symm_inv i j)]

private theorem box_pop (a : R) :
    (plane k).box m.g m.u (pop a) =
      pop (bil (m.map jb).u (joint k) (joint k) * a) := by
  simp only [box, trace, hess, nabla1, plane_pop, mul_pop, jb_christ_plane, zero_mul, map_zero,
    Finset.sum_const_zero, sub_zero, ← map_sum]
  congr 1
  simp only [bil, GPair.map_u, mmap]
  tens_ring

-- Transport of a scalar with pure mixed source. Single slots must
-- vanish since their frequencies along the rays are units;
-- thus transport acts on the mixed slot simply by multiplication.

private theorem transport_pop {v : V4 (Jet R)} (vel : vmap jb v = ℓ)
    (tr : Jet R) {a} (eq : ∑ i, v i * plane k i tr = pop a)
    (nonzero : ∀ c, IsUnit (k c ⬝ᵥ ℓ)) :
    a = (joint k ⬝ᵥ ℓ) * jc tr := by
  subst ℓ
  have z (c) : js c tr = 0 := by
    apply (nonzero c).mul_left_cancel
    have t := congrArg (js c) eq
    simp only [map_sum, js_mul, js_plane, jb_plane, js_pop] at t
    unfold dotProduct vmap
    tens_ring [t]
  have t := congrArg jc eq
  simp only [map_sum, jc_mul, jc_plane, js_plane, jb_plane, jc_pop, z] at t
  unfold dotProduct vmap
  tens_ring [t]

private theorem bochner_norm {D : Diff i4 R} {m : GPair R} {ω : V4 R}
    (vac : Vacuum D m) (closed : D.IsClosed ω) {x y z}
    (n : bil m.u ω ω = x) (bx : D.box m.g m.u x = y)
    (pz : pair m.u (D.nabla1 m.g m.u ω) (D.nabla1 m.g m.u ω) = z) :
    ∑ i, mv m.u ω i * D i (trace m.u (D.nabla1 m.g m.u ω)) = y * half - z := by
  subst x y z
  rw [D.bochner m.pair closed]
  simp [show D.ric _ _ = 0 from vac, bil]

include vl in
/-- Mixed plane-wave Bochner output. -/
theorem bochner_depth (vac : Vacuum (plane k) m) {s : Bool → R}
    (closed : (plane k).IsClosed ω)
    (ws : ∀ c i, js c (ω i) = -(s c * k c i))
    {β : R} (n : bil m.u ω ω = pop (2 * ℓ 0 * β))
    (nonzero : ∀ c, IsUnit (k c ⬝ᵥ ℓ)) :
    ∃ a, ballast (m.map jb).u ℓ k * β =
      gleam (m.map jb).u ℓ k (slot m) + (joint k ⬝ᵥ ℓ) * a := by
  have hv : vmap jb (mv m.u ω) = ℓ := by funext; simp [mv, ← vl, GPair.sharp]
  have b := bochner_norm vac closed n (box_pop _) (pair_pop jb_nabla)
  rewrite [pop_mul, RingHom.map_rat_algebraMap, ← map_sub] at b
  have e := transport_pop hv _ b nonzero
  refine ⟨2 * (k false ⬝ᵥ ℓ) * (k true ⬝ᵥ ℓ) *
    jc (trace m.u ((plane k).nabla1 m.g m.u ω)), ?_⟩
  rewrite [gleam, sheen_eq vl ws n false, sheen_eq vl ws n true, pair_smul, ballast]
  tens_ring [e]

end

/-! ## Naturality for passage maps -/

variable {S : Type} [CommRing S] [Algebra ℚ S]

namespace RLink

variable {ι : Type}
variable {D : Diff ι R} {P : Diff ι S} (p : RLink D P)
variable {k t : V4 R} {k' t' : V4 S} {b u : M4 R} {b' u' : M4 S}

theorem sheen (ht : p.vec t t') (hk : p.vec k k') (hb : p.mat b b') :
    p.mat (sheen t k b) (sheen t' k' b') := by
  have kt := p.dot hk ht
  have bt := p.mv hb ht
  intro i j
  unfold Beat.sheen
  rw [sq, sq]
  exact p.add (p.sub (p.mul (p.mul kt kt) (hb i j))
    (p.mul kt (p.add (p.mul (hk i) (bt j)) (p.mul (hk j) (bt i)))))
    (p.mul (p.mul (p.bil hb ht ht) (hk i)) (hk j))

variable {k : Bool → V4 R} {k' : Bool → V4 S}
  {b : Bool → M4 R} {b' : Bool → M4 S}

theorem gleam (hu : p.mat u u') (ht : p.vec t t') (hk : ∀ c, p.vec (k c) (k' c))
    (hb : ∀ c, p.mat (b c) (b' c)) :
    p.rel (gleam u t k b) (gleam u' t' k' b') := by
  have a (c) := p.sheen ht (hk c) (hb c)
  exact p.sum fun i => p.sum fun j => p.sum fun s => p.sum fun t =>
    p.mul (p.mul (p.mul (hu i s) (hu j t)) (a false i j)) (a true s t)

theorem joint (hk : ∀ c, p.vec (k c) (k' c)) :
    p.vec (joint k) (joint k') := fun _ => p.add (hk _ _) (hk _ _)

theorem ballast (hu : p.mat u u') (ht : p.vec t t') (hk : ∀ c, p.vec (k c) (k' c)) :
    p.rel (ballast u t k) (ballast u' t' k') :=
  p.mul (p.mul (p.mul (p.mul p.two (p.dot (hk _) ht)) (p.dot (hk _) ht))
    (p.bil hu (p.joint hk) (p.joint hk))) (ht _)

end RLink

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
