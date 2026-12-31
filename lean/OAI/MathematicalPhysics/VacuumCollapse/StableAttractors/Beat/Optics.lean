module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Vacuum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Reducing vacuum oscillations

Continuing `Vacuum`: the equations in geometric optics, proved over
abstract differential rings.

* `polar`, `undo`, normal slice. `dRic_peak`: vacuum expansion through
  the first two orders. `OpticLaw`: normal-slice transport system.
* `Sol.singlePeak`: central single-mode calculation. From linearized
  vacuum on the total geometry (dark as dual number), the transport
  equation survives reduction, provided exact nullity holds even on the
  total geometry. The primal mode is small at the order of interest.
* `plane`: frozen two-wave jets. `Sol.pop_plane`: a pure mixed reduced
  variation satisfies the Ricci principal equation for the sum frequency.
* `tune`, `RPass.toPlane`: scaling the differential and demodulating.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing

open Diff
open scoped DualNumber Quick

variable {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

/-! ## Demodulation -/

/-- `F` oscillates with (scaled) frequency `-k`, hence
multiplication by `F` demodulates a wave of frequency `k`. -/
abbrev Fall (D : Diff ι R) (h : R) (k : ι → R) (F : R) : Prop :=
  ∀ i, h * D i F = -(F * k i)

section
variable {D : Diff ι R} {k l : ι → R} {h F G : R}

theorem Fall.mul (df : Fall D h k F) (dg : Fall D h l G) :
    Fall D h (k+l) (F*G) := by
  intro i
  rw [D.mul, Pi.add_apply]
  tens_ring [df i, dg i]

theorem Fall.scale (df : Fall D h k F) (dg : ∀ i, D i G = 0) :
    Fall D h k (G*F) := by
  intro i
  rw [D.mul]
  tens_ring [df i, dg i]

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem Fall.map {P : Diff ι S} {f} (df : Fall D h k F) (hf : Hom D P f) :
    Fall P (f h) (vmap f k) (f F) := by
  intro i
  rw [← hf, ← map_mul, df, map_neg, map_mul]

theorem Fall.step (df : Fall D h k F) {x y} (e : F * x = y) (i) :
    F * (h * D i x) = h * D i y + k i * y := by
  rw [← e, D.mul]
  tens_ring [df i]

end

/-! ## Gauge symbol and normal slice

When `k ⬝ᵥ t = 1`, the gauge symbol at `k`, followed by contraction
against `t`, is an isomorphism. We use a normal slice with
`b(·, t) = 0`; contraction then gives a particularly easy way to
identify residual gauge terms or prove vanishing.
-/

/-- Symmetric product / gauge symbol. -/
def polar (k v : V4 R) : M4 R :=
  fun i j => k i * v j + k j * v i

local notation "half" => algebraMap ℚ R (1/2)

/-- Inverse to the gauge symbol after contraction against test vector `t`. -/
def reset (k t v : V4 R) : V4 R := fun i => v i - half * k i * (t ⬝ᵥ v)

/-- Left inverse for the gauge symbol. -/
def undo (k t : V4 R) (b : M4 R) : V4 R := reset k t (mv b t)

section
variable {k t : V4 R} (e : k ⬝ᵥ t = 1)
include e

theorem undo_polar (v : V4 R) : undo k t (polar k v) = v := by
  funext i
  unfold undo reset mv polar
  unfold dotProduct at *
  tens_ring [e]

theorem polar_reset (v : V4 R) : mv (polar k (reset k t v)) t = v := by
  funext i
  unfold polar reset mv
  unfold dotProduct at *
  tens_ring [e]

theorem polar_zero {v : V4 R} (h : mv (polar k v) t = 0) : v = 0 := by
  rw [← undo_polar e v, undo, h]
  funext i
  simp [reset]

end

/-- Lorenz constraint. -/
def lor (m : GPair R) (k : V4 R) (b : M4 R) : V4 R :=
  fun i => (∑ j, m.sharp k j * b j i) - half * k i * trace m.u b

section
variable {m : GPair R} {k t : V4 R} {b : M4 R}

theorem lor_conformal_polar (n : bil m.u k k = 0) (a : R) (v : V4 R) (i) :
    lor m k (a • m.g + polar k v) i = - a * k i := by
  simp only [lor, GPair.sharp, mv, trace, Pi.add_apply, polar, Pi.smul_apply, smul_eq_mul]
  unfold bil at n
  tens_ring [n, m.pair.mul, m.pair.symm, m.pair.symm_inv]

/-- Away from the characteristic set, a principal equation of this
shape has only the zero solution in the normal slice. -/
theorem of_nonnull (e : k ⬝ᵥ t = 1) (nu : IsUnit (bil m.u k k)) (normal : mv b t = 0)
    {v : V4 R} (sym : bil m.u k k • b = polar k v) : b = 0 := by
  have z : v = 0 := by
    apply polar_zero e; rw [← sym]
    funext i
    simp only [mv, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact show bil m.u k k * mv b t i = 0 by rw [normal]; simp
  funext i j
  apply nu.mul_left_cancel
  change (bil m.u k k • b) i j = _; rw [sym, z]; simp [polar]

end

section
variable {D : Diff i4 R} {k : V4 R} {h F : R}
  (dh : ∀ i, D i h = 0) (df : Fall D h k F)

include dh df in
/-- Gauge contribution after demodulating by `F`. `V` is the scaled
demodulated gauge displacement, after factoring out `h`. -/
theorem lie_demod (uh : IsUnit h) (m : GPair R) {v V : V4 R}
    (eq : F • v = h • V) :
    F • D.lie v m.g = polar k (m.flat V) + h • D.lie V m.g := by
  have ve (a) : F * v a = h * V a := congrFun eq a
  have de (i a) : F * D i (v a) = k i * V a + h * D i (V a) := by
    apply uh.mul_left_cancel
    have e := df.step (ve a) i
    rw [D.mul, dh] at e
    tens_ring [e]
  funext i j
  simp only [Diff.lie, Pi.add_apply, polar, GPair.flat, mv, Pi.smul_apply, smul_eq_mul]
  tens_ring [de, ve, m.pair.symm]

end

/-! ## Linearized Ricci expansion

Here and below, `h` is an inverse-frequency parameter (think
`(iK)⁻¹`), `k` the wave covector.
-/

section
variable (D : Diff i4 R) (m : GPair R)

/-- Lorenz gauge operator. Its symbol at `k` is `lor`. -/
def ldiv (b : M4 R) (i : i4) :=
  D.div2 m.g m.u b i - half * D i (trace m.u b)

def symN (v : V4 R) (i j : i4) :=
  D.nabla1 m.g m.u v i j + D.nabla1 m.g m.u v j i

def expansion (k : V4 R) := trace m.u (D.nabla1 m.g m.u k)

/-- Classical transport operator with the divergence correction. -/
def optic (k : V4 R) (b : M4 R) (i j : i4) :=
  2 * (∑ a, m.sharp k a * D.nabla2 m.g m.u b a i j) + expansion D m k * b i j

private theorem symN_ldiv (b : M4 R) (i j) :
    symN D m (ldiv D m b) i j =
      D.nabla1 m.g m.u (D.div2 m.g m.u b) i j +
      D.nabla1 m.g m.u (D.div2 m.g m.u b) j i - D.hess m.g m.u (trace m.u b) i j := by
  simp only [symN, hess, nabla1, ldiv, D.sub, D.mul, D.rat]
  tens_ring [D.christ_symm m.pair.symm m.u, D.swap]

/-- Lichnerowicz remainder is linear of order zero. -/
private theorem lich_smul {b : M4 R} (hs : Symm b) (p : R) (i j) :
    let L := fun a => 2 * D.dRic m.g m.u a i j +
      D.box2 m.g m.u a i j - symN D m (ldiv D m a) i j
    L (p • b) = p * L b := by
  have hs' : Symm (p • b) := symm_mmap (p * ·) hs
  dsimp only
  rw [D.dRic_wave m.pair hs', D.dRic_wave m.pair hs, symN_ldiv, symN_ldiv]
  simp only [Pi.smul_apply, smul_eq_mul]
  tens_ring

variable {D} {F h : R} {k : V4 R} (dh : ∀ i, D i h = 0)
  (df : Fall D h k F) (b a : M4 R) (e : ∀ i j, F * b i j = a i j)
include df e

private theorem nabla2_peak (r i j) :
    h * F * D.nabla2 m.g m.u b r i j =
      h * D.nabla2 m.g m.u a r i j + k r * a i j := by
  unfold nabla2
  tens_ring [df.step (e i j) r, e]

private theorem ldiv_peak (i) :
    h * F * ldiv D m b i = h * ldiv D m a i + lor m k a i := by
  have tr : F * trace m.u b = trace m.u a := by unfold trace; tens_ring [e]
  unfold ldiv div2 lor GPair.sharp mv
  tens_ring [nabla2_peak m df b a e, df.step tr i, m.pair.symm_inv]

include dh

private theorem symN_peak (i j) :
    h^2 * F * symN D m (ldiv D m b) i j =
      h^2 * symN D m (ldiv D m a) i j +
      h * (polar k (ldiv D m a) i j + symN D m (lor m k a) i j) +
      polar k (lor m k a) i j := by
  have l := ldiv_peak m df b a e
  have d (r t) := (df.scale dh).step (l t) r
  simp only [D.add, D.mul, dh] at d
  unfold symN nabla1 polar
  tens_ring [l, d]

private theorem box_peak (i j) :
    h^2 * F * D.box2 m.g m.u b i j =
      h^2 * D.box2 m.g m.u a i j +
      h * optic D m k a i j + bil m.u k k * a i j := by
  have n := nabla2_peak m df b a e
  have r (s t i j) := (df.scale dh).step (n t i j) s
  simp only [D.add, D.mul, dh] at r
  have d (i j k) : D i (a j k) =
      D.nabla2 m.g m.u a i j k +
      ∑ l, (D.christ m.g m.u l i j * a l k + D.christ m.g m.u l i k * a j l) :=
    by rw [nabla2, sub_add_cancel]
  unfold box2 nabla3 optic expansion trace nabla1 GPair.sharp mv bil
  tens_ring [m.pair.symm_inv, n, r, d]

/-- Linearized Ricci on demodulation (so `a` is shorthand for `F • b`). -/
theorem dRic_peak (hs : Symm b) (i j) :
    h^2 * F * 2 * D.dRic m.g m.u b i j =
      h^2 * 2 * D.dRic m.g m.u a i j +
        h * (polar k (ldiv D m a) i j + symN D m (lor m k a) i j - optic D m k a i j) +
        (polar k (lor m k a) i j - bil m.u k k * a i j) := by
  have E := lich_smul D m hs F i j
  rw [show F • b = a from funext fun _ => funext (e _)] at E
  have Q := congrArg (h^2 * ·) E
  dsimp only at Q
  tens_ring [Q, box_peak m dh df b a e i j, symN_peak m dh df b a e i j]

end

/-- Subprincipal package for the vacuum amplitude equation. -/
def subAmp (D : Diff i4 R) (m : GPair R) (h : R) (k : V4 R) (b : M4 R) (i j : i4) :=
  optic D m k b i j - (polar k (ldiv D m b) i j + symN D m (lor m k b) i j) -
    h * 2 * D.dRic m.g m.u b i j

section
variable {D : Diff i4 R} {m : GPair R} {h F : R} {k t : V4 R} {b : M4 R}

/-- At a null wave, the order-zero term in the scaled expansion is
just the polarization of `lor`. We can solve for `lor/h`, getting two
conclusions at once:
* `lor` is small (a controlled multiple of `h`).
* The subprincipal package itself is polar.

These survive reduction, together implying the optical transport
equations. Key to use exact nullity *before* reducing. -/
theorem Sol.subAmp (r : Sol D m b)
    (uh : IsUnit h) (dh : ∀ i, D i h = 0) (df : Fall D h k F)
    (kt : k ⬝ᵥ t = 1) (n : bil m.u k k = 0) :
    let a := F • b
    let J := subAmp D m h k a
    lor m k a = h • undo k t J ∧ J = polar k (undo k t J) := by
  intro a J
  obtain ⟨s, hs⟩ := uh.exists_right_inv
  have jEq : J = polar k (s • lor m k a) := by
    funext i j
    apply uh.mul_left_cancel
    have E := dRic_peak m dh df b a (fun _ _ => rfl) r.sym i j
    simp only [r.lin, Pi.zero_apply, mul_zero, n, zero_mul, sub_zero] at E
    simp only [J, Beat.subAmp, polar, Pi.smul_apply, smul_eq_mul] at E ⊢
    tens_ring [E, hs]
  rw [jEq, undo_polar kt, smul_smul, hs, one_smul]
  exact ⟨rfl, rfl⟩

end

/-! ## Optical transport in the normal slice

If in the reduced ring (`h` disappears) we have the normal slice
condition and the conclusions of `Sol.subAmp`, then `lor` vanishes;
so we are left with the equation that `optic` is polar. Contracting
against `t` this fixes the right side; we get honest transport even
without projecting.
-/

section
variable (D : Diff i4 R) (m : GPair R) (k t : V4 R)

/-- Connection matrix along the ray. -/
def alongRay (i j : i4) := ∑ a, m.sharp k a * D.christ m.g m.u i a j

def covRay (i : i4) :=
  (∑ a, m.sharp k a * D a (t i)) + mv (alongRay D m k) t i

/-- Explicit transport coefficients in normal slice. -/
def rayCoupling (i j a b : i4) :=
  let e (i j : i4) : R := if i = j then 1 else 0
  alongRay D m k a i * e j b + alongRay D m k b j * e i a -
    half * expansion D m k * e i a * e j b -
    (k i * e j a + k j * e i a) * covRay D m k t b

/-- Optical transport and polarization. -/
structure OpticLaw (b : M4 R) : Prop where
  gauge : lor m k b = 0
  transport (i j : i4) :
    ∑ a, m.sharp k a * D a (b i j) =
      ∑ a, ∑ c, rayCoupling D m k t i j a c * b a c

variable {D m k t} {b : M4 R}

private theorem optic_contract (bn : mv b t = 0) (i) :
    mv (optic D m k b) t i = -2 * mv b (covRay D m k t) i := by
  have n (i) : ∑ j, b i j * t j = 0 := congrFun bn i
  have d (a i) := congrArg (D a) (n i)
  simp only [D.sum, D.mul, D.zero] at d
  unfold optic nabla2 covRay mv alongRay
  tens_ring [n, d]

private theorem optic_rhs (kt : k ⬝ᵥ t = 1) (bs : Symm b) (bn : mv b t = 0)
    {v : V4 R} (h : optic D m k b = polar k v) (i) :
    v i = -2 * mv b (covRay D m k t) i := by
  rw [← undo_polar kt v, ← h, undo, reset, dotProduct]
  simp only [optic_contract bn]
  have n (i) : ∑ j, b i j * t j = 0 := congrFun bn i
  unfold mv
  tens_ring [bs, n]

theorem OpticLaw.of_subAmp (kt : k ⬝ᵥ t = 1) (bs : Symm b) (bn : mv b t = 0)
    (hl : lor m k b = 0) {v} (eq : subAmp D m 0 k b = polar k v) :
    OpticLaw D m k t b where
  gauge := hl
  transport i j := by
    have h : optic D m k b = polar k (v + ldiv D m b) := by
      funext i j
      have e := congrFun (congrFun eq i) j
      simp only [subAmp, polar, symN, nabla1, hl, Pi.zero_apply, Diff.zero, mul_zero,
        Finset.sum_const_zero, sub_self, add_zero, zero_mul, sub_zero] at e
      simp only [polar, Pi.add_apply]
      tens_ring [e]
    have f := congrFun (congrFun h i) j
    simp only [polar, optic_rhs kt bs bn h] at f
    unfold optic nabla2 mv at f
    unfold rayCoupling alongRay
    tens_ring [f]

end

/-! ### Reduction -/

section
variable {D : Diff i4 R} {P : Diff i4 S}
  {m : GPair R} {n : GPair S} {k t : V4 R} {k' t' : V4 S} {b : M4 R} {b' : M4 S}

namespace RLink

variable (p : RLink D P)

theorem lor (hm : p.metric m n) (hk : p.vec k k') (hb : p.mat b b') :
    p.vec (lor m k b) (lor n k' b') :=
  fun i => p.sub (p.sum fun j => p.mul (p.mv hm.2 hk j) (hb j i))
    (p.mul (p.mul (p.rat _) (hk i)) (p.trace hm.2 hb))

theorem polar (hk : p.vec k k') (ht : p.vec t t') :
    p.mat (polar k t) (polar k' t') :=
  fun i j => p.add (p.mul (hk i) (ht j)) (p.mul (hk j) (ht i))

theorem reset (hk : p.vec k k') (ht : p.vec t t') {v v'} (hv : p.vec v v') :
    p.vec (reset k t v) (reset k' t' v') :=
  fun i => p.sub (hv i) (p.mul (p.mul (p.rat _) (hk i)) (p.dot ht hv))

theorem undo (hk : p.vec k k') (ht : p.vec t t') (hb : p.mat b b') :
    p.vec (undo k t b) (undo k' t' b') :=
  p.reset hk ht (p.mv hb ht)

theorem expansion (hm : p.metric m n) (hk : p.vec k k') :
    p.rel (expansion D m k) (expansion P n k') :=
  p.trace hm.2 (p.nabla1 hm.1 hm.2 hk)

theorem subAmp (hm : p.metric m n) {h h'} (hh : p.rel h h')
    (hk : p.vec k k') (hb : p.mat b b') :
    p.mat (subAmp D m h k b) (subAmp P n h' k' b') := by
  have dv : p.vec (ldiv D m b) (ldiv P n b') :=
    fun i => p.sub (p.div2 hm.1 hm.2 hb i)
      (p.mul (p.rat _) (p.deriv i (p.trace hm.2 hb)))
  have sy := p.nabla1 hm.1 hm.2 (p.lor hm hk hb)
  have oo : p.mat (optic D m k b) (optic P n k' b') :=
    fun i j => p.add (p.mul p.two (p.sum fun a =>
      p.mul (p.mv hm.2 hk a) (p.nabla2 hm.1 hm.2 hb a i j)))
      (p.mul (p.expansion hm hk) (hb i j))

  exact fun i j => p.sub
    (p.sub (oo i j) (p.add (p.polar hk dv i j) (p.add (sy i j) (sy j i))))
    (p.mul (p.mul hh p.two) (p.dRic hm.1 hm.2 hb i j))

theorem rayCoupling (hm : p.metric m n) (hk : p.vec k k') (ht : p.vec t t')
    (i j a b) :
    p.rel (rayCoupling D m k t i j a b) (rayCoupling P n k' t' i j a b) := by
  have hl := p.mv hm.2 hk
  have ha : p.mat (alongRay D m k) (alongRay P n k') :=
    fun i j => p.sum fun a => p.mul (hl a) (p.christ hm.1 hm.2 i a j)
  have hc : p.vec (covRay D m k t) (covRay P n k' t') :=
    fun i => p.add (p.sum fun a => p.mul (hl a) (p.deriv a (ht i))) (p.mv ha ht i)
  exact p.sub
    (p.sub (p.add (p.mul (ha a i) (p.delta j b)) (p.mul (ha b j) (p.delta i a)))
      (p.mul (p.mul (p.mul (p.rat _) (p.expansion hm hk)) (p.delta i a)) (p.delta j b)))
    (p.mul (p.add (p.mul (hk i) (p.delta j a)) (p.mul (hk j) (p.delta i a))) (hc b))

end RLink

variable (p : RPass D P)

/-- Reduction of the two orders simultaneously through any differential
quotient in which `h` vanishes. -/
theorem RPass.opticLaw (hm : p.metric m n) (hk : p.vec k k') (ht : p.vec t t')
    {h F : R} (hh : p.rel h 0) (uh : IsUnit h) (dh : ∀ i, D i h = 0) (df : Fall D h k F)
    (hb : p.mat (F • b) b')
    (kt : k ⬝ᵥ t = 1) (null : Diff.bil m.u k k = 0)
    (normal : Diff.mv b' t' = 0) (r : Sol D m b) :
    OpticLaw P n k' t' b' := by
  have sym : Symm (F • b) := symm_mmap (F * ·) r.sym
  obtain ⟨l, j⟩ := r.subAmp uh dh df kt null
  have J := p.subAmp hm hh hk hb
  have u := p.undo hk ht J
  refine OpticLaw.of_subAmp (p.eq kt (p.dot hk ht) p.one) (p.symmetry hb sym) normal ?_
    (v := undo k' t' (subAmp P n 0 k' b')) ?_
  · funext i
    exact (p.eq (congrFun l i) (p.lor hm hk hb i) (p.mul hh (u i))).trans (zero_mul _)
  · funext a b
    exact p.eq (congrFun (congrFun j a) b) (J a b) (p.polar hk u a b)

end

/-! ### Reduction also on duals -/

section
open TrivSqZeroExt
attribute [local simp] fst_sum snd_sum

/-- For a pure infinitesimal, only the base geometry counts. -/
theorem OpticLaw.snd_of_zero {D : Diff i4 R} {n : GPair R[ε]} {k t : V4 R[ε]} {b : M4 R[ε]}
    (o : OpticLaw D.onDual n k t b) (z : ∀ i j, (b i j).fst = 0) :
    OpticLaw D (n.map db) (vmap db k) (vmap db t) (mmap snd b) := by
  let p := (hom_db D).pass
  have m : p.metric n (n.map db) := (hom_db D).metric _
  have hk : p.vec k (vmap db k) := fun _ => rfl
  have hl (a) : (n.sharp k a).fst = (n.map db).sharp (vmap db k) a := p.mv m.2 hk a
  constructor
  · funext i
    have h := congrArg snd (congrFun o.gauge i)
    simp only [lor, trace, Pi.zero_apply, snd_sub, snd_sum, DualNumber.snd_mul, hl, z,
      fst_mul, fst_sum, mul_zero, add_zero, Finset.sum_const_zero, snd_zero] at h
    exact h
  · intro i j
    have hc (a c) :
        (rayCoupling D.onDual n k t i j a c).fst =
        rayCoupling D (n.map db) (vmap db k) (vmap db t) i j a c :=
      p.rayCoupling m hk (fun _ => rfl) _ _ _ _
    have h := congrArg snd (o.transport i j)
    simp only [snd_sum, DualNumber.snd_mul, hl, onDual_snd, onDual_fst, z, Diff.zero,
      mul_zero, add_zero, hc] at h
    exact h

variable {D : Diff i4 R} {P : Diff i4 S} (p : RPass D P)
  {M : GPair R[ε]} {w : M4 R[ε]} {N : GPair S}
  {k t : V4 R} {k' t' : V4 S} {b w' : M4 S}

set_option backward.isDefEq.respectTransparency.types false in
theorem dual_null {m : GPair R} {b : M4 R} (sym : Symm b)
    (n : bil m.u k k = 0) (v : bil b (m.sharp k) (m.sharp k) = 0) :
    bil (m.dual sym).u (vmap inl k) (vmap inl k) = 0 := by
  apply ext
  · simpa [GPair.dual, bil] using n
  · rw [norm_snd]
    change 2 * (m.sharp k ⬝ᵥ 0) - bil b (m.sharp k) (m.sharp k) = 0
    rw [v, dotProduct_zero, mul_zero, sub_zero]

set_option backward.isDefEq.respectTransparency.types false in
/-- Single variation reduction. Demodulate the single mode (both
metric and dark variation), at an order such that the reduction
kills the metric mode. Crucial that `k` stays null under dark variation.
Then the reduced dark mode satisfies homogeneous transport if gauged. -/
theorem Sol.singlePeak (r : Sol D.onDual M w)
    (hm : p.metric (M.map db) N) (hw : p.mat (mmap db w) w')
    (hk : p.vec k k') (ht : p.vec t t') (kt : k ⬝ᵥ t = 1)
    (n : bil (M.map db).u k k = 0)
    (v : bil (mmap db w) ((M.map db).sharp k) ((M.map db).sharp k) = 0)
    {h F : R} (hh : p.rel h 0) (uh : IsUnit h) (dh : ∀ i, D i h = 0) (df : Fall D h k F)
    (mg : p.mat (F • M.snd) 0) (mb : p.mat (F • mmap snd w) b)
    (normal : mv b t' = 0) :
    OpticLaw P N k' t' b := by
  -- View `r` also with the other (dark) slot as background
  -- (`r.switch`). Thus over the duals we have a metric `m`
  -- and a variation `B`; apply the reduction theorem to this.
  let m := (M.map db).dual (r.map (hom_db D)).sym
  let n' := N.dual (p.symmetry hw (r.map (hom_db D)).sym)
  let B := dual2 M.snd (mmap snd w)
  let B' := dual2 0 b
  have met : p.dual.metric m n' :=
    ⟨fun i j => ⟨hm.1 i j, hw i j⟩, fun i j => ⟨hm.2 i j, p.dInv hm.2 hw i j⟩⟩
  have dem : p.dual.mat ((inl F : R[ε]) • B) B' := by
    intro i j
    refine ⟨mg i j, ?_⟩
    simpa [B, B', dual2] using mb i j
  have f : Hom D D.onDual (inlHom R R) := by
    intro i x
    apply ext
    · rfl
    · exact (D.zero _).symm
  have o : OpticLaw P.onDual n' (vmap inl k') (vmap inl t') B' := by
    refine p.dual.opticLaw (k := vmap inl k) (t := vmap inl t) (h := inlHom R R h) met
      (fun i => ⟨hk i, p.zero⟩) (fun i => ⟨ht i, p.zero⟩)
      ⟨hh, p.zero⟩ (uh.map _) ?_ (df.map f) dem ?_ (dual_null _ n v) ?_ r.switch
    · intro i; rw [← f, dh, map_zero]
    · exact f.pass.eq kt (f.pass.dot (fun _ => rfl) (fun _ => rfl)) f.pass.one
    · funext i; apply ext
      · simp [B', dual2, mv]
      · simpa [B', dual2, mv] using congrFun normal i
  exact o.snd_of_zero (fun _ _ => rfl)

end

/-! ## Frozen plane-wave jets -/

/-- Frozen plane-wave jets. `k false` (left axis),
`k true` (right axis) are the wave covectors. -/
def plane (k : Bool → ι → R) : Diff ι (Jet R) :=
  Jet.twist still (k false) (k true) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Joint frequency. -/
def joint {X : Type} [Add X] (k : Bool → X) := k false + k true

section
omit [Algebra ℚ R]

section
variable (k : Bool → ι → R) (i : ι) (x : Jet R) (c : Bool)

@[simp] theorem jb_plane : jb (plane k i x) = 0 := rfl

@[simp] theorem js_plane : js c (plane k i x) = k c i * js c x := by
  rw [← zero_add (k c i * _)]
  cases c <;> rfl

@[simp] theorem jc_plane : jc (plane k i x) = joint k i * jc x := by
  rw [← zero_add (joint k i * _)]
  exact Jet.twist₁₂ (D := still) (k := k false) (l := k true)
    (hk := fun _ _ => rfl) (hl := fun _ _ => rfl) _ _

end

/-- Injection of a pure mixed term. -/
def pop : R →+ Jet R where
  toFun := Jet.of 0 0
  map_zero' := rfl
  map_add' x y := by apply jet_ext <;> simp

section
variable (x : Jet R) (y : R)

@[simp] theorem jb_pop : jb (pop y) = 0 := rfl
@[simp] theorem js_pop (c) : js c (pop y) = 0 := by cases c <;> rfl
@[simp] theorem jc_pop : jc (pop y) = y := rfl

theorem mul_pop : x * pop y = pop (jb x * y) := by
  apply jet_ext <;> simp [js_mul, jc_mul]

theorem pop_mul : pop y * x = pop (y * jb x) := by
  rw [mul_comm, mul_pop, mul_comm]

theorem plane_pop (k : Bool → ι → R) (i) :
    plane k i (pop y) = pop (joint k i * y) := by
  apply jet_ext <;> simp

end

theorem pop_injective : Function.Injective (pop (R := R)) :=
  fun _ _ e => congrArg jc e

theorem jetD_pop (D : Diff ι R) (i) (x) :
    D.onJets i (pop x) = pop (D i x) := by apply jet_ext <;> simp

theorem lie_pop (D : Diff i4 R) (v : V4 R) (g : M4 (Jet R)) :
    D.onJets.lie (vmap pop v) g = mmap pop (D.lie v (mmap jb g)) := by
  funext i j
  simp [Diff.lie, pop_mul, jetD_pop]

end

section
variable {k : Bool → V4 R} {m : GPair (Jet R)}

theorem jb_christ_plane (i j l) :
    jb ((plane k).christ m.g m.u i j l) = 0 := by
  have f : Hom (plane k) still jb := fun _ _ => rfl
  have pair := f.metric m
  trans still.christ (m.map jb).g (m.map jb).u i j l
  · exact f.pass.christ pair.1 pair.2 i j l
  · simp [christ, still]

/-- The mixed vacuum equation for a pure mixed variation. -/
theorem Sol.pop_plane {b : M4 R} (r : Sol (plane k) m (mmap pop b)) :
    bil (m.map jb).u (joint k) (joint k) • b =
      polar (joint k) (lor (m.map jb) (joint k) b) := by
  have sy : Symm b := fun i j => pop_injective (r.sym i j)
  have dn (i j a c) :
      (plane k).nabla3 m.g m.u ((plane k).nabla2 m.g m.u (mmap pop b)) i j a c =
      pop (joint k i * (joint k j * b a c)) := by
    simp [nabla3, nabla2, mul_pop, plane_pop, jb_christ_plane]
  funext i j
  have h := (plane k).dRic_nabla m.pair r.sym i j
  rw [r.lin] at h
  have h' := congrArg jc h
  simp only [Pi.zero_apply, mul_zero, dn, ← map_add, pop_mul, RingHom.map_rat_algebraMap,
    ← map_sub, mul_pop] at h'
  simp only [map_zero, map_sum, jc_pop] at h'
  have u (a c) := congrArg jb (m.pair.symm_inv a c)
  simp only [Pi.smul_apply, smul_eq_mul, bil, polar, lor, GPair.sharp, mv, trace, GPair.map_u, mmap]
  tens_ring [u, sy, h']

end

/-! ## Demodulation and reduction to plane -/

section

/-- Demodulate jets (scale each slot). -/
def tune (f : Bool → R) : Jet R →+* Jet R :=
  Jet.scale (RingHom.id R) (f false) (f true)

section
omit [Algebra ℚ R] [Algebra ℚ S]
variable (f : Bool → R) (x : Jet R)

@[simp] theorem jb_tune : jb (tune f x) = jb x := rfl
@[simp] theorem js_tune (c) : js c (tune f x) = f c * js c x := by cases c <;> rfl
@[simp] theorem jc_tune : jc (tune f x) = f false * f true * jc x := Jet.scale₁₂ ..

@[simp] theorem tune_jin (x : R) : tune f (jin x) = jin x := by apply jet_ext <;> simp

theorem jmap_tune (e : R →+* S) :
    jmap e (tune f x) = tune (vmap e f) (jmap e x) := by
  apply jet_ext <;> simp

end

/-- Uniform rescaling of derivatives. -/
def shrink (D : Diff ι R) (h : R) (hh : ∀ i, D i h = 0) : Diff ι R where
  D i a := h * D i a
  add i x y := by rw [D.add, mul_add]
  mul i x y := by rw [D.mul]; tens_ring
  swap i j x := by simp only [D.mul, hh, zero_mul]; rw [D.swap i j]

variable {D : Diff ι R} {P : Diff ι S}

def RPass.change (p : RPass D P) {D' : Diff ι R} {P' : Diff ι S} (f : R →+* R)
    (hd : ∀ i x y, p.rel (f x) y → p.rel (f (D' i x)) (P' i y)) :
    RPass D' P' where
  rel x := p.rel (f x)
  add a b := by rw [map_add]; exact p.add a b
  mul a b := by rw [map_mul]; exact p.mul a b
  rat q := by rw [RingHom.map_rat_algebraMap]; exact p.rat q
  deriv i := hd i _ _
  uniq := p.uniq

namespace RLink
variable (p : RLink D P)
  {f : Bool → R} {h : R} (hh : p.rel h 0)
  {k : Bool → ι → R} {l : Bool → ι → S} (hk : ∀ c, p.vec (k c) (l c))
  (df : ∀ c, Fall D h (k c) (f c))
include hh

/-- Leading-order differentiation of a demodulated oscillation. -/
theorem demod {k : ι → R} {u} (du : Fall D h k u) (i : ι) {l} (hk : p.rel (k i) l)
    {x y} (hx : p.rel (u * x) y) : p.rel (u * (h * D i x)) (l * y) := by
  rw [du.step rfl]
  simpa only [zero_mul, zero_add] using p.add (p.mul hh (p.deriv i hx)) (p.mul hk hx)

include hk df
theorem demod_jet {x : Jet R} {y : Jet S} (i) (hx : p.jets.rel (tune f x) y) :
    p.jets.rel (tune f (jin h * D.onJets i x)) (plane l i y) := by
  simp only [jets_iff, jb_tune, js_tune, jc_tune] at hx ⊢
  simp only [map_mul, jb_jin, js_mul, js_jin, jc_mul, jc_jin, zero_mul, add_zero, jb_d, js_d, jc_d,
    jb_plane, js_plane, jc_plane]
  refine ⟨?_, fun c => p.demod hh (df c) i (hk c i) (hx.2.1 c), ?_⟩
  · simpa using p.mul hh (p.deriv i hx.1)
  · exact p.demod hh ((df _).mul (df _)) i (p.add (hk false i) (hk true i)) hx.2.2

end RLink

omit [Algebra ℚ R] in
theorem const_jin {h} (dh : ∀ i, D i h = 0) (i) : D.onJets i (jin h) = 0 := by
  apply jet_ext <;> simp [dh]

/-- Reduction to plane waves. If `p` is a reduction killing `h`
(e.g. take principal symbols), lift `p` to jets with a demodulation;
this is a differential-algebra map from the geometry with scaled
derivatives to `plane`. So for instance, Ricci-flatness of a jet metric
will imply Ricci-flatness (for `plane`) of its demodulated reduction,
since we can scale the derivatives in Ricci. -/
def RPass.toPlane (p : RPass D P) {h} (dh : ∀ i, D i h = 0) (hh : p.rel h 0)
    {k : Bool → ι → R} {l : Bool → ι → S} (hk : ∀ c, p.vec (k c) (l c))
    {f : Bool → R} (df : ∀ c, Fall D h (k c) (f c)) :
    RPass (shrink D.onJets (jin h) (const_jin dh)) (plane l) :=
  p.jets.change (tune f) (fun i _ _ => p.demod_jet hh hk df i)

end

section
variable {D : Diff i4 R} {m : GPair R} {w : M4 R}

private theorem Vacuum.scale (r : Vacuum D m) {h} (dh : ∀ i, D i h = 0)
    {E : Diff i4 R} (s : ∀ i x, E i x = h * D i x) :
    Vacuum E m := by
  have c (k i j) : E.christ m.g m.u k i j = h * D.christ m.g m.u k i j := by
    simp only [christ, s]; tens_ring
  have e : E.ric m.g m.u = h^2 • D.ric m.g m.u := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, ric, curvature, c, s, D.mul, dh]
    tens_ring
  rw [Vacuum, e, r, smul_zero]

theorem Vacuum.shrink (r : Vacuum D m) {h} (dh : ∀ i, D i h = 0) :
    Vacuum (shrink D h dh) m :=
  r.scale dh (fun _ _ => rfl)

open TrivSqZeroExt in
theorem Sol.shrink (r : Sol D m w) {h} (dh : ∀ i, D i h = 0) :
    Sol (shrink D h dh) m w := by
  rw [← vacuum_dual (hs := r.sym)]
  refine ((vacuum_dual (hs := r.sym)).mpr r).scale (h := inl h) ?_ ?_
  · intro i; apply ext <;> simp [dh]
  · intro i x; apply ext <;> simp [Beat.shrink]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
