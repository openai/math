module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Gleam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Depot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# The beat coefficient from Bochner; bracket conjugation

Abstract calculation of the beat signal from two probe waves ([V], J4).

* `sound_rayD`: from the phase equation on two-wave jets, by conjugating
  successively with single generators `G`, extract a new mixed unknown
  (`sound`) whose derivative has no contribution from unknown single
  phases. The forcing comes from the `chord`, a mixed Hamiltonian; and
  the source (in the application, this is from the dark metric).
* `Driven.emission`: precise decomposition after demodulation;
  `demodChord` is the beat amplitude. Also, control given metric control.
* `beat_identity`: exact principal-level formula for this amplitude,
  modulo a multiple of the resonance function. By a momentum shift, we
  turn the beat into an eikonal defect. See `bochner_depth`.
* `factor_gleam`: reduce from the actual beat to the principal level.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing
open scoped Quick

open Diff

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {S : Type} [CommRing S] [Algebra ℚ S]

/-! ## Removing unknown single phases -/

section
variable (Dz : Diff iZ R)

theorem bracket_add (x y z : R) :
    bracket Dz x (y+z) = bracket Dz x y + bracket Dz x z := by
  simp only [bracket, Diff.add]
  tens_ring

theorem add_bracket (x y z : R) :
    bracket Dz (x+y) z = bracket Dz x z + bracket Dz y z := by
  simp only [bracket, Diff.add]
  tens_ring

omit [Algebra ℚ R] in
@[simp] theorem zero_bracket (x : R) : bracket Dz 0 x = 0 := by simp [bracket]

theorem jacobi (x y z : R) :
    bracket Dz x (bracket Dz y z) =
      bracket Dz (bracket Dz x y) z + bracket Dz y (bracket Dz x z) := by
  have a := rayD_bracket Dz x y z
  have b := rayD_bracket Dz 0 y z
  simp only [rayD, zero_bracket, add_zero, bracket_add, add_bracket] at a b
  tens_ring [a, b]

/-- Hamiltonian beat. The mixed Hamiltonian after the left conjugation
(the right conjugation gives no further change to this slot if the left
single has been killed). -/
def chord (G : Bool → R) (H : Jet R) :=
  jc H + bracket Dz (G false) (js true H)

/-- Mixed slot of the transformed function. First use the left
generator, then the right. -/
def sound (G : Bool → R) (y : Jet R) :=
  chord Dz G y +
    bracket Dz (G true) (js false y + bracket Dz (G false) (jb y))

omit [Algebra ℚ R] in
theorem sound_zero (G) (h : ∀ c, G c = 0) (y) :
    sound Dz G y = jc y := by simp [sound, chord, h]

variable {Dz} {P : Diff iZ S} {f : R →+* S}

theorem Hom.sound (hf : Hom Dz P f) (G y) :
    f (sound Dz G y) = sound P (vmap f G) (jmap f y) := by
  simp [Beat.sound, chord, hf.bracket]

variable (Dz)

theorem js_rayD (H y) (c) :
    js c (rayD Dz.onJets H y) =
      rayD Dz (jb H) (js c y) + bracket Dz (js c H) (jb y) := by
  simp only [rayD, bracket, map_add, map_sum, map_sub, js_mul, dx, dp, restrictDiff, js_d, jb_d]
  tens_ring

theorem jc_rayD (H y) :
    jc (rayD Dz.onJets H y) =
      rayD Dz (jb H) (jc y) + bracket Dz (jc H) (jb y) +
        bracket Dz (js false H) (js true y) + bracket Dz (js true H) (js false y) := by
  simp only [rayD, bracket, map_add, map_sum, map_sub, jc_mul,
    dx, dp, restrictDiff, jc_d, js_d, jb_d]
  tens_ring

variable {Dz}

/-- Conjugated transport equation. -/
theorem sound_rayD {G : Bool → R} {H : Jet R} (gen : ∀ c, rayD Dz (jb H) (G c) = js c H)
    (y : Jet R) :
    rayD Dz (jb H) (sound Dz G y) =
      sound Dz G (rayD Dz.onJets H y) - bracket Dz (chord Dz G H) (jb y) := by
  simp only [sound, chord, jc_rayD, js_rayD, (hom_jb Dz).rayD,
    bracket_add, add_bracket, rayD_add, rayD_bracket, gen]
  tens_ring [jacobi Dz (G false) (js true H) (jb y)]

end

/-! ## Explicit demodulation of the conjugated equation -/

section
variable (Dz : Diff iZ R)

/-- Momentum derivative along the spatial part of a covector. -/
def slotD (k : V4 R) (x : R) := ∑ a : i3, k a.succ * dp Dz a x

/-- Ray directional derivative of a phase with gradient k. -/
def slip (H : R) (k : V4 R) := k 0 + slotD Dz k H

/-- Modulated exponential of negative phase; h denotes semiclassical scale. -/
structure Burst (h : R) (k : V4 R) (F : R) : Prop where
  vertical : Ground Dz F
  spatial : Fall (dx Dz) h k F

/-- Envelope of a Poisson action. First input generator
is modulated by `k` and carries an extra factor of `h`. -/
def twang (h : R) (k l : V4 R) (s y : R) :=
  h * bracket Dz s y + y * slotD Dz l s - s * slotD Dz k y

variable {Dz} {h : R} {k l : V4 R} {F G : R}

omit [Algebra ℚ R] in
theorem Burst.one : Burst Dz h 0 1 where
  vertical i := Diff.one ..
  spatial i := by simp

theorem Burst.mul (a : Burst Dz h k F) (b : Burst Dz h l G) :
    Burst Dz h (k + l) (F * G) where
  vertical := a.vertical.mul b.vertical
  spatial := a.spatial.mul b.spatial

theorem Burst.rayD (a : Burst Dz h k F) (H x : R) :
    h * (F * rayD Dz H x) =
      h * rayD Dz H (F * x) + slip Dz H k * (F * x) := by
  simp only [Beat.rayD, slip, slotD, bracket, Diff.mul, a.vertical]
  tens_ring [a.spatial]

theorem Burst.bracket (a : Burst Dz h k F) (b : Burst Dz h l G) (x y : R) :
    h * (F*G * bracket Dz x y) =
      twang Dz h k l (F*x) (G*y) := by
  simp only [twang, Beat.bracket, slotD, Diff.mul, a.vertical, b.vertical]
  tens_ring [a.spatial, b.spatial]

variable (dh : ∀ i, Dz i h = 0) (uh : IsUnit h)
include dh uh

theorem Burst.bracket_scaled (a : Burst Dz h k F) (b : Burst Dz h l G)
    {x s : R} (e : F*x = h*s) (y : R) :
    F*G * Beat.bracket Dz x y = twang Dz h k l s (G*y) := by
  apply uh.mul_left_cancel
  rw [a.bracket b, e]
  simp only [twang, Beat.bracket, slotD, dx, dp, restrictDiff, Diff.mul, dh]
  tens_ring

theorem Burst.rayD_scaled (a : Burst Dz h k F) {x s : R} (e : F*x = h*s) (H) :
    F * Beat.rayD Dz H x = slip Dz H k * s + h * Beat.rayD Dz H s := by
  have z : Beat.rayD Dz H h = 0 := by
    simp [Beat.rayD, Beat.bracket, dx, dp, restrictDiff, dh]
  apply uh.mul_left_cancel
  rw [a.rayD, e, rayD_mul, z]
  tens_ring

end

section
variable (Dz : Diff iZ R) (h : R) (k : Bool → V4 R) (s : Bool → R)

/-- Beat amplitude. -/
def demodChord (f : Jet R) :=
  jc f + twang Dz h (k false) (k true) (s false) (js true f)

/-- Envelope of the transformed mixed slot, from a given envelope. -/
def demodSound (f : Jet R) :=
  demodChord Dz h k s f +
    twang Dz h (k true) (k false) (s true)
      (js false f + twang Dz h (k false) 0 (s false) (jb f))

/-- Conjugation data for two waves of frequencies `k`. Here `h` is
the semiclassical scale, `F` the demodulating waves (negative phases),
`G` the generators, `s` their amplitudes (`F G = h s`). -/
structure Driven (F G : Bool → R) (H : Jet R) : Prop where
  dh : ∀ i, Dz i h = 0
  unit : IsUnit h
  burst : ∀ c, Burst Dz h (k c) (F c)
  env : ∀ c, F c * G c = h * s c
  gen : ∀ c, rayD Dz (jb H) (G c) = js c H

variable {Dz h k s} {F G} {H} (d : Driven Dz h k s F G H)
include d

namespace Driven

theorem tune_chord (y) :
    F false * F true * chord Dz G y = demodChord Dz h k s (tune F y) := by
  rw [chord, mul_add, (d.burst false).bracket_scaled d.dh d.unit (d.burst true) (d.env false),
    demodChord, jc_tune, js_tune]

theorem tune_sound (y : Jet R) :
    (F false * F true) * sound Dz G y =
      demodSound Dz h k s (tune F y) := by
  rw [sound, demodSound, mul_add, d.tune_chord]
  congr 1
  rw [mul_comm (F false), (d.burst true).bracket_scaled d.dh d.unit (d.burst false) (d.env true)]
  have b := (d.burst false).bracket_scaled d.dh d.unit Burst.one (d.env false) (jb y)
  rw [mul_one, one_mul] at b
  rw [mul_add, b, js_tune, jb_tune]

theorem tune_single (c) :
    js c (tune F H) =
      slip Dz (jb H) (k c) * s c + h * rayD Dz (jb H) (s c) := by
  rw [js_tune, ← d.gen, (d.burst c).rayD_scaled d.dh d.unit (d.env c)]

/-- Demodulated mixed forcing. The contribution of the original source
(`demodSound` term) appears only in lower order. -/
theorem emission (y : Jet R) :
    let β := demodChord Dz h k s (tune F H)
    h * (F false * F true * rayD Dz (jb H) (sound Dz G y)) =
      β * slotD Dz (joint k) (jb y) +
      h * (demodSound Dz h k s (tune F (rayD Dz.onJets H y)) -
        bracket Dz β (jb y)) := by
  dsimp only
  rw [← d.tune_chord, sound_rayD d.gen, mul_sub, d.tune_sound]
  have u : Burst Dz h (joint k) (F false * F true) := (d.burst false).mul (d.burst true)
  have e := u.bracket Burst.one (chord Dz G H) (jb y)
  have z (x : R) : slotD Dz 0 x = 0 := by simp [slotD]
  rw [mul_one, twang, one_mul, z] at e
  tens_ring [e]

end Driven
end

/-! ## Naturality and control of both amplitudes -/

namespace RLink

variable {Dz : Diff iZ R} {P : Diff iZ S} (p : RLink Dz P)

theorem slotD {k k' x y} (hk : p.vec k k') (hx : p.rel x y) :
    p.rel (slotD Dz k x) (slotD P k' y) :=
  p.sum fun _ => p.mul (hk _) (p.deriv _ hx)

theorem slip {k k' x y} (hk : p.vec k k') (hx : p.rel x y) :
    p.rel (slip Dz x k) (slip P y k') :=
  p.add (hk _) (p.slotD hk hx)

theorem twang {k k' l l' x x' y y' h h'}
    (hh : p.rel h h') (hk : p.vec k k') (hl : p.vec l l')
    (hx : p.rel x x') (hy : p.rel y y') :
    p.rel (twang Dz h k l x y) (twang P h' k' l' x' y') :=
  p.sub (p.add (p.mul hh (p.bracket hx hy)) (p.mul hy (p.slotD hl hx))) (p.mul hx (p.slotD hk hy))

section
variable {k : Bool → V4 R} {k' : Bool → V4 S} {s : Bool → R} {s' : Bool → S}
  {h h'} (hh : p.rel h h') (hk : ∀ c, p.vec (k c) (k' c)) (hs : p.vec s s')
  {H H'} (ha : p.jets.rel H H')
include hh hk hs ha

theorem demodChord :
    p.rel (demodChord Dz h k s H) (demodChord P h' k' s' H') :=
  let ⟨_, j, m⟩ := p.jets_iff.mp ha
  p.add m (p.twang hh (hk _) (hk _) (hs _) (j _))

theorem demodSound :
    p.rel (demodSound Dz h k s H) (demodSound P h' k' s' H') :=
  let ⟨base, j, _⟩ := p.jets_iff.mp ha
  p.add (p.demodChord hh hk hs ha)
    (p.twang hh (hk _) (hk _) (hs _)
      (p.add (j _) (p.twang hh (hk _) (fun _ => p.zero) (hs _) base)))

end

variable (b : Depot Dz)

/-- Envelope control for the source follows from control of
the shell data and dark metric source. -/
theorem ray_signal {s : Shell (Jet R)} {w : M4 (Jet R)} {y F}
    (r : s.Scan Dz.onJets w y) (hs : b.jets.Regular (s.map (tune F)))
    (hw : b.jets.hasM (mmap (tune F) w)) :
    b.jets.has (tune F (Beat.rayD Dz.onJets s.H y)) := by
  apply b.jets.cancel hs.inv
  apply b.jets.cancel b.jets.inv_two
  have f := hom_still (tune F)
  have l := (f.shell s).ell
  have e := f.pass.eq r
    (f.pass.mul (f.pass.mul f.pass.two (l 0)) (show f.pass.rel _ (tune F _) from rfl))
    (f.pass.bil (fun _ _ => rfl) l l)
  rw [← mul_assoc, e]
  exact b.jets.bil hw hs.ell hs.ell

end RLink

/-! ## Principal-level beat identity

Now work with `plane` (freezing the waves; `h = 0`). We will
substitute in the shell null equation, displacing the momentum
by nilpotents to produce a closed covector up to a defect in its
time component.
-/

section
omit [Algebra ℚ R]

theorem ground_d_jet {Dz : Diff iZ R} {x} :
    Ground Dz.onJets x ↔
      Ground Dz (jb x) ∧ (∀ c, Ground Dz (js c x)) ∧ Ground Dz (jc x) := by
  dsimp only [Ground, dp, restrictDiff]
  constructor
  · intro h
    exact ⟨fun a => by rw [← jb_d, h, map_zero],
      fun c a => by rw [← js_d, h, map_zero],
      fun a => by rw [← jc_d, h, map_zero]⟩
  · rintro ⟨b, s, m⟩ a
    apply jet_ext <;> simp [b, s, m]

theorem Ground.tune {Dz : Diff iZ R} {x} (h : Ground Dz.onJets x) {F : Bool → R}
    (hf : ∀ c, Ground Dz (F c)) : Ground Dz.onJets (tune F x) := by
  rw [ground_d_jet] at h ⊢
  simp only [jb_tune, js_tune, jc_tune]
  exact ⟨h.1, fun c => (hf c).mul (h.2.1 c), ((hf _).mul (hf _)).mul h.2.2⟩

end

section
variable (Dz : Diff iZ R)

section
omit [Algebra ℚ R]

theorem slotD_zero {x} (hx : Ground Dz x) (k : V4 R) : slotD Dz k x = 0 := by
  simp [slotD, hx]

@[simp] theorem slotD_of_zero (k : V4 R) : slotD Dz k 0 = 0 := by simp [slotD]

theorem slotD_add (k : V4 R) (x y) :
    slotD Dz k (x+y) = slotD Dz k x + slotD Dz k y := by
  simp [slotD, Diff.add, mul_add, Finset.sum_add_distrib]

end

theorem slotD_mul (k : V4 R) (x y) :
    slotD Dz k (x*y) = slotD Dz k x * y + x * slotD Dz k y := by
  simp only [slotD, Diff.mul]
  tens_ring

variable (k : Bool → V4 R) (s : Bool → R)

private def tilt := s true * slotD Dz (k true) (s false)

private def slide (x : Jet R) (c : Bool) :=
  js c x + (-s c) * slotD Dz (k c) (jb x)

private theorem slide_add (x y) (c) :
    slide Dz k s (x+y) c = slide Dz k s x c + slide Dz k s y c := by
  simp only [slide, map_add, slotD_add]; tens_ring

private theorem slide_mul (x y) (c) :
    slide Dz k s (x*y) c = jb x * slide Dz k s y c + slide Dz k s x c * jb y := by
  simp only [slide, js_mul, map_mul, slotD_mul]; tens_ring

-- Think of the endomorphism
--   (1 - R s₂ k₂·∂p + LR tilt k₂·∂p) ∘ (1 - L s₁ k₁·∂p)
-- where L and R are the jet variables.

/-- Momentum translation: first a left kick, then a right kick
(with a mixed component correcting for their ordering). -/
private def shifted (x : Jet R) :=
  Jet.of (jb x) (slide Dz k s x) (jc x
    - s false * slotD Dz (k false) (js true x)
    - s true * slotD Dz (k true) (slide Dz k s x false)
    + tilt Dz k s * slotD Dz (k true) (jb x))

omit [Algebra ℚ R] in
private theorem shifted_ground {x} (hx : Ground Dz.onJets x) :
    shifted Dz k s x = x := by
  obtain ⟨hb, hs, -⟩ := ground_d_jet.mp hx
  apply jet_ext <;> simp [shifted, slide, slotD_zero Dz hb,
    slotD_zero Dz (hs true), slotD_zero Dz (hs false)]

private def shift : Jet R →+* Jet R where
  toFun := shifted Dz k s
  map_zero' := shifted_ground _ _ _ (fun _ => Diff.zero ..)
  map_one' := shifted_ground _ _ _ (fun _ => Diff.one ..)
  map_add' x y := by
    apply jet_ext
    · exact jb.map_add x y
    · intro c
      rw [map_add, shifted, shifted, shifted, js_of, js_of, js_of, slide_add]
    · simp only [shifted, AddMonoidHom.map_add, jc_of, RingHom.map_add, slide_add, slotD_add]
      tens_ring
  map_mul' x y := by
    apply jet_ext
    · exact jb.map_mul x y
    · intro c
      simp only [shifted, js_mul, jb_of, js_of, slide_mul]
    · simp only [shifted, jc_mul, jb_of, js_of, jc_of, RingHom.map_mul, slide_mul, js_mul, slotD_add,
        slotD_mul]
      unfold slide
      tens_ring

variable {Dz k s} {r : Shell (Jet R)}
  (pr : r.Pinned)
  (pd : ∀ a b, dp Dz a (jb (r.p b)) = if a = b then 1 else 0)
  (sH : ∀ c, js c r.H = slip Dz (jb r.H) (k c) * s c)

include pd in
omit [Algebra ℚ R] in
private theorem slotP (v : V4 R) (a) : slotD Dz v (jb (r.p a)) = v a.succ := by
  simp [slotD, pd]

include pr pd sH

private theorem slide_q (i) (c) : slide Dz k s (r.q i) c = -(s c * k c i) := by
  induction i using Fin.cases with
  | zero =>
    simp only [Shell.q_zero, slide, map_neg, sH, slip, slotD, Diff.neg]
    tens_ring
  | succ a =>
    rw [Shell.q_succ, pr a, slide, js_jin, jb_jin, slotP pd, zero_add, neg_mul]

variable (hk : ∀ c i, Ground Dz (k c i))
include hk

-- On q, the left coefficient after the first kick is -s₁k₁.
-- Differentiating it with the second kick yields tilt k₁; the
-- mixed correction has been chosen to give tilt k₂ (spatial
-- components), to put their sum in the joint direction. Thus
-- the sole remaining defect lies in the time component.

private theorem jc_shift_q (i) :
    jc (shift Dz k s (r.q i)) +
      (if i = 0 then demodChord Dz 0 k s r.H else 0) =
    tilt Dz k s * joint k i := by
  have h : slotD Dz (k true) (slide Dz k s (r.q i) false) =
      - (slotD Dz (k true) (s false) * k false i) := by
    rw [slide_q pr pd sH]
    simp only [slotD, Diff.neg, Diff.mul, hk]
    tens_ring
  change jc (shifted Dz k s (r.q i)) + _ = _
  rw [shifted, jc_of, h]
  clear h
  induction i using Fin.cases with
  | zero =>
    simp only [Shell.q_zero, map_neg, ite_eq_left, demodChord, twang, sH, joint, Pi.add_apply, tilt,
      slip, slotD, Diff.neg]
    tens_ring
  | succ a =>
    rw [ite_eq_right (Fin.succ_ne_zero a), Shell.q_succ, pr a, jc_jin, js_jin, slotD_of_zero, jb_jin,
      slotP pd]
    simp only [joint, Pi.add_apply, tilt]; tens_ring

omit pr pd sH hk in
private theorem norm_shift {m : GPair (Jet R)} {q : V4 (Jet R)}
    (n : bil m.u q q = 0) (v : V4 R) :
    bil m.u (q + vmap pop v) (q + vmap pop v) =
      pop (2 * ((m.map jb).sharp (vmap jb q) ⬝ᵥ v)) := by
  have eq :
      bil m.u (q + vmap pop v) (q + vmap pop v) =
      2 * (m.sharp q ⬝ᵥ vmap pop v) := by
    have z (i j) : pop (v i) * pop (v j) = 0 := by simp [mul_pop]
    unfold bil at n
    simp only [bil, Pi.add_apply, vmap, GPair.sharp, mv, dotProduct]
    tens_ring [n, z, m.pair.symm_inv]
  rw [eq]
  have e (i) : jb (m.sharp q i) = (m.map jb).sharp (vmap jb q) i :=
    (hom_still (jb (R := R))).pass.mv (fun _ _ => rfl) (fun _ => rfl) i
  simp only [dotProduct, vmap, mul_pop, e, ← map_sum, map_ofNat]

/-- The mixed interaction coefficient from Hamiltonian conjugation
satisfies the Bochner identity, with explicit RHS from the singles
plus a multiple of the resonance function. -/
theorem beat_identity
    (vac : Vacuum (plane k) r.toGPair)
    (base : ∀ i j, Ground Dz.onJets (r.u i j))
    (n : bil r.u r.q r.q = 0)
    (nz : ∀ c, IsUnit (k c ⬝ᵥ (r.map jb).ell)) :
    ∃ a, ballast (r.map jb).u (r.map jb).ell k * demodChord Dz 0 k s r.H =
      gleam (r.map jb).u (r.map jb).ell k (slot r.toGPair) +
      (joint k ⬝ᵥ (r.map jb).ell) * a := by
  let Q := vmap (shift Dz k s) r.q
  have z : bil r.u Q Q = 0 := by
    let f := (hom_still (shift Dz k s)).pass
    exact f.eq n (f.bil (fun i j => shifted_ground Dz k s (base i j))
      (fun _ => rfl) (fun _ => rfl)) f.zero
  let v := fun i : i4 => if i = 0 then demodChord Dz 0 k s r.H else 0
  let ω := Q + vmap pop v
  have e : (r.toGPair.map jb).sharp (vmap jb Q) = (r.map jb).ell := by
    rw [Shell.ell, Shell.map_q]
    rfl
  have ws (c i) : js c (ω i) = -(s c * k c i) := by
    rw [show ω i = shifted Dz k s (r.q i) + pop (v i) from rfl, map_add, js_pop, add_zero,
      shifted, js_of, slide_q pr pd sH]
  have wc (i) : jc (ω i) = tilt Dz k s * joint k i := by
    simp only [ω, Pi.add_apply, map_add, vmap, jc_pop]
    exact jc_shift_q pr pd sH hk i
  refine bochner_depth (by rw [← e, show vmap jb ω = vmap jb Q by funext; simp [ω]])
    vac ?_ ws ?_ nz
  · intro i j
    apply jet_ext
    · simp
    · intro c
      rw [js_plane, js_plane, ws, ws]
      tens_ring
    · rw [jc_plane, jc_plane, wc, wc]
      tens_ring
  · unfold ω
    rw [norm_shift z, e, mul_assoc]
    simp [dotProduct, v]

end

/-! ## Reduction of the interaction coefficient -/

variable {Dz : Diff iZ R} {P : Diff iZ S}

omit [Algebra ℚ R] in
theorem Shell.Pinned.tune {r : Shell (Jet R)} (h : r.Pinned) (F : Bool → R) :
    (r.map (tune F)).Pinned := by
  intro a
  rw [Shell.map_p, vmap, h, tune_jin, jb_jin]

theorem Shell.Laws.dot_ell {s : Shell R} (h : s.Laws Dz) (k : V4 R) :
    k ⬝ᵥ s.ell = slip Dz s.H k * s.ell 0 := by
  rw [dotProduct, Fin.sum_univ_succ]
  unfold slip slotD
  tens_ring [h.velocity]

namespace RLink

variable {p : RLink Dz P} {r : Shell (Jet R)} {r' : Shell (Jet S)}

theorem shell.center (h : p.jets.shell r r') :
    p.shell (r.map jb) (r'.map jb) where
  metric := ⟨fun i j => (h.metric.1 i j).1.1, fun i j => (h.metric.2 i j).1.1⟩
  coord i := (h.coord i).1.1
  H := h.H.1.1

theorem shell.slots (h : p.jets.shell r r') (c) :
    p.mat (slot r.toGPair c) (slot r'.toGPair c) :=
  fun i j => (p.jets_iff.mp (h.metric.1 i j)).2.1 c

theorem jets_jin {x y} (h : p.rel x y) : p.jets.rel (jin x) (jin y) :=
  ⟨⟨h, p.zero⟩, p.dual.zero⟩

end RLink

/-- Divisibility after reduction. -/
def RPass.factor (p : RPass Dz P) (x y : R) : Prop :=
  ∃ x' a, p.rel x x' ∧ p.rel y (x' * a)

/-- The resonance signal equation after reduction.
Apply this with `p` the principal-symbol relation for phase-space
amplitudes. Modulo the resonance equation in the principal ring,
the beat coefficient (times the ballast) can be replaced with an
expression in known singles. -/
theorem factor_gleam (p : RPass Dz P) {b} (all : p.Covers b)
    {h : R} (small : p.rel h 0)
    {k : Bool → V4 R} {F G s : Bool → R}
    {r : Shell (Jet R)}
    (law : r.Laws Dz.onJets)
    (vac : Vacuum (dx Dz.onJets) r.toGPair)
    (mom : r.Pinned)
    (d : Driven Dz h k s F G r.H)
    (reg : b.jets.Regular (r.map (tune F)))
    (dk : ∀ c i, Ground Dz (k c i)) (hk : ∀ c, b.hasV (k c)) (hs : b.hasV s)
    (nz : ∀ c, b.HasInv (k c ⬝ᵥ (r.map jb).ell)) :
    let u := (r.map jb).u
    let l := (r.map jb).ell
    let t := r.map (tune F)
    p.factor (slip Dz (jb r.H) (joint k))
      (ballast u l k * demodChord Dz h k s t.H - gleam u l k (slot t.toGPair)) := by
  intro u l t
  -- Reduce the shells (with demodulation), frequencies and generator amplitudes.
  choose k' rk using fun c i => all (hk c i)
  choose s' rs using fun c => all (hs c)
  obtain ⟨r', rr⟩ := all.jets.shell reg
  have c0 : p.shell (r.map jb) (r'.map jb) := rr.center

  -- Hypotheses of the beat identity in the reduced ring.
  have law₀ := law.map (hom_jb Dz)
  have mom' : r'.Pinned := fun a =>
    p.jets.eq ((mom.tune F) a) (rr.coord _) (RLink.jets_jin (c0.coord a))
  have pd' (a c) : dp P a (jb (r'.p c)) = if a = c then 1 else 0 :=
    p.dp_p c0 _ _ (law₀.dp_p a c)
  have sH' (c) : js c r'.H = slip P (jb r'.H) (k' c) * s' c := by
    have rel := p.add (p.mul (p.slip (rk c) c0.H) (rs c))
      (p.mul small (p.rayD c0.H (rs c)))
    have e := p.eq (d.tune_single c) ((p.jets_iff.mp rr.H).2.1 c) rel
    rw [zero_mul, add_zero] at e
    exact e
  have vac' : Vacuum (plane k') r'.toGPair :=
    (p.horizontal.toPlane (fun _ => d.dh _) small rk (fun c => (d.burst c).spatial)).vacuum
      rr.metric (Vacuum.shrink vac (fun _ => const_jin d.dh _))
  have base' (i j) : Ground P.onJets (r'.u i j) :=
    p.jets.ground (rr.metric.2 i j)
      ((law.u_base i j).tune (fun c => (d.burst c).vertical))
  obtain ⟨a, e⟩ := beat_identity mom' pd' sH'
    (fun c i => p.ground (rk c i) (dk c i)) vac' base'
    (p.jets.null rr (Shell.null_map law.null _))
    (fun c => all.unit (p.dot (rk c) c0.ell) (nz c))

  -- The identity says the discrepancy reduces to a multiple of slip.
  have slip' := p.slip (p.joint rk) c0.H
  have res := p.eq (law₀.dot_ell _) (p.dot (p.joint rk) c0.ell) (p.mul slip' (c0.ell 0))
  have fin := p.sub
    (p.mul (p.ballast c0.metric.2 c0.ell rk) (p.demodChord small rk rs rr.H))
    (p.gleam c0.metric.2 c0.ell rk rr.slots)
  rw [e, add_sub_cancel_left, res, mul_assoc] at fin
  exact ⟨_, _, slip', fin⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
