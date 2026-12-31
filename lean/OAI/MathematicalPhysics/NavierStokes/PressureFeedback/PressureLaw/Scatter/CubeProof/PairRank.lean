module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.CubeProof.Scalar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.FramesAndStationMoments


open OAI.Analysis NormEstimates OAI.LinearAlgebra.CrossProduct

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Scatter.CubeProof

open Set AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## The adapted planes

Pointwise quartic formula. Take u, v the unit normals to the two station
planes (not to be confused with layer normals). Adapt plane coordinates
to their intersection vector z. Pass between these modes and the actual
transport modes of the planes. All identities work even if z vanishes;
we divide out its squared length only at good residual angles.
-/

section

open Matrix
variable [Scale]

/-- Newton numerator, for two symmetric trace-free tensors. -/
def symbol (r : AsymptoticVector3) (A B : AsymptoticMatrix3) : 𝓡 :=
  105 * ((A *ᵥ r) ⬝ᵥ r) * ((B *ᵥ r) ⬝ᵥ r) -
    60 * (r ⬝ᵥ r) * ((A *ᵥ r) ⬝ᵥ (B *ᵥ r)) +
    6 * (r ⬝ᵥ r)^2 * contract A B

lemma symbol_comm (r : AsymptoticVector3) (A B : AsymptoticMatrix3) :
    symbol r A B = symbol r B A := by
  rw [symbol, symbol, contract_comm, dotProduct_comm _ (B *ᵥ r)]
  ring

lemma symbol_add (r : AsymptoticVector3) (A B C : AsymptoticMatrix3) :
    symbol r A (B + C) = symbol r A B + symbol r A C := by
  simp only [symbol, add_mulVec, contract_add, add_dotProduct, dotProduct_add]
  ring

lemma symbol_smul (r : AsymptoticVector3) (A : AsymptoticMatrix3) (t : 𝓡) (B : AsymptoticMatrix3) :
    symbol r A (t • B) = t * symbol r A B := by
  simp only [symbol, smul_mulVec, contract_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma smul_symbol (r : AsymptoticVector3) (t : 𝓡) (A B : AsymptoticMatrix3) :
    symbol r (t • A) B = t * symbol r A B := by
  rw [symbol_comm, symbol_smul, symbol_comm]

/-- Plane tensor in adapted coordinates. -/
def mix (x z : AsymptoticVector3) (a b : 𝓡) : AsymptoticMatrix3 :=
  a • (vecMulVec x x - vecMulVec z z) + b • twins x z

lemma mix_vec (x z : AsymptoticVector3) (a b : 𝓡) (r : AsymptoticVector3) :
    mix x z a b *ᵥ r = (a * (x ⬝ᵥ r) + b * (z ⬝ᵥ r)) • x + (b * (x ⬝ᵥ r) - a * (z ⬝ᵥ r)) • z := by
  simp only [mix, twins, add_mulVec, smul_mulVec, sub_mulVec, outer_mulVec,
    smul_add, smul_sub, smul_smul, add_smul, sub_smul]
  abel

/-- Station plane in lamp l with mode argument w,
normal u and dual tangent p. -/
structure Plane (l : Lamp) (w u p : AsymptoticVector3) : Prop where
  OK : l.OK
  unit : u ⬝ᵥ u = 1
  normal : u ⬝ᵥ l.n = 0
  tangent : u ⬝ᵥ l.w w = 0
  dual : p ⬝ᵥ l.w w = 1
  dual_normal : p ⬝ᵥ l.n = 0
  dual_u : p ⬝ᵥ u = 0

variable {l : Lamp}

lemma Plane.span {w u p : AsymptoticVector3} (h : Plane l w u p)
    {A : AsymptoticMatrix3} (hs : STF A) (hz : A *ᵥ u = 0) :
    A = pairM A p p • l.modeD w + pairM A p l.n • l.modeM w := by
  have frame := basis_three (l.w w) u l.n p u l.n
    h.dual h.dual_u h.dual_normal h.tangent h.unit h.normal
    ((dotProduct_comm ..).trans (l.w_dot_n w))
    ((dotProduct_comm ..).trans h.normal) h.OK.n_dot
  have hu v : pairM A v u = 0 := by rw [pairM, hz, dotProduct_zero]
  simpa only [pairM_comm hs.1 u l.n, hu, zero_smul, add_zero, Lamp.strip_square, Lamp.strip_twins]
    using (h.OK.expand hs frame).symm

lemma Plane.span_mix {w u p x z : AsymptoticVector3} (h : Plane l w u p)
    (hxx : x ⬝ᵥ x = z ⬝ᵥ z) (hxz : x ⬝ᵥ z = 0)
    (hxu : x ⬝ᵥ u = 0) (hzu : z ⬝ᵥ u = 0) (a b : 𝓡) :
    mix x z a b =
      pairM (mix x z a b) p p • l.modeD w +
      pairM (mix x z a b) p l.n • l.modeM w := by
  refine h.span ?_ (by simp [mix_vec, hxu, hzu])
  constructor
  · simp [mix, twins, transpose_vecMulVec, add_comm]
  · simp [mix, twins, trace_vecMulVec, hxx, hxz, (dotProduct_comm ..).trans hxz]

lemma source_plane (hl : l.OK) :
    Plane l (fixed 0) l.q (l.size⁻¹ • l.p) := by
  have e : l.w (fixed 0) = l.size • l.p := by rw [l.w_fixed, hl.size_p]; simp
  refine ⟨hl, hl.q_dot, (dotProduct_comm ..).trans l.n_dot_q, ?_, ?_, ?_, ?_⟩
  · rw [e, dotProduct_comm, smul_dotProduct, l.p_dot_q, smul_zero]
  · simp [e, hl.p_dot, hl.size_ne]
  · simp [l.p_dot_n]
  · simp [l.p_dot_q]

/-- Fake-receiver tangent with frame coordinates a, b. -/
def tangent (l : Lamp) (a b : 𝓡) : AsymptoticVector3 := a • l.p + b • l.q

/-- Station coordinates in w basis. -/
def coord (l : Lamp) (v : AsymptoticVector3) : AsymptoticVector3 :=
  (l.dualW 0 ⬝ᵥ v) • asymptoticUnitVec 0 + (l.dualW 1 ⬝ᵥ v) • asymptoticUnitVec 1

lemma target_plane (hl : l.OK) {a b : 𝓡} (hab : a^2 + b^2 = 1) :
    Plane l (coord l (tangent l a b)) (tangent l (-b) a) (tangent l a b) := by
  have hn x y : l.n ⬝ᵥ tangent l x y = 0 := by
    simp [tangent, (dotProduct_comm ..).trans l.p_dot_n, l.n_dot_q]
  have dot x y z t : tangent l x y ⬝ᵥ tangent l z t = x * z + y * t := by
    simp [tangent, l.p_dot_q, (dotProduct_comm ..).trans l.p_dot_q, hl.p_dot, hl.q_dot, mul_comm]
  have e : l.w (coord l (tangent l a b)) = tangent l a b := by
    have h := triple_expansion hl.basis_w (tangent l a b)
    rw [hn, zero_smul, add_zero] at h
    rw [coord, l.w_add, l.w_smul, l.w_smul, h]
  constructor
  · exact hl
  · rw [dot, ← hab]; ring
  · rw [dotProduct_comm, hn]
  · rw [e, dot]; ring
  · rw [e, dot, ← hab]; ring
  · rw [dotProduct_comm, hn]
  · rw [dot]; ring

/-! ### The adapted coordinates -/

def proj (u v : AsymptoticVector3) : AsymptoticVector3 := v - (u ⬝ᵥ v) • u

/-- Coordinates adapted to normals u, v. x, y are projected vectors;
z is the cross product. t cosine. -/
structure Adapted (u v x y z : AsymptoticVector3) (t : 𝓡) : Prop where
  ux : x ⬝ᵥ u = 0
  uz : z ⬝ᵥ u = 0
  vy : y ⬝ᵥ v = 0
  vz : z ⬝ᵥ v = 0
  zz : z ⬝ᵥ z = 1 - t^2
  xx : x ⬝ᵥ x = z ⬝ᵥ z
  yy : y ⬝ᵥ y = z ⬝ᵥ z
  xz : x ⬝ᵥ z = 0
  yz : y ⬝ᵥ z = 0
  xy : x ⬝ᵥ y = -t * (1 - t^2)
  decomp (r : AsymptoticVector3) :
    (1 - t^2) • r = (y ⬝ᵥ r) • u + (x ⬝ᵥ r) • v + (z ⬝ᵥ r) • z
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  uv : u ⬝ᵥ v = t

variable {u v x y z : AsymptoticVector3} {t : 𝓡}

lemma adapted_proj (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    Adapted u v (proj u v) (proj v u) (crossProduct u v) (u ⬝ᵥ v) := by
  let z := crossProduct u v
  have hz : z ⬝ᵥ z = 1 - (u ⬝ᵥ v)^2 := by
    rw [cross_dot_cross, hu, hv, dotProduct_comm v u, sq, one_mul]
  have decomp (r : AsymptoticVector3) :
      (1 - (u ⬝ᵥ v)^2) • r =
      (proj v u ⬝ᵥ r) • u + (proj u v ⬝ᵥ r) • v + (z ⬝ᵥ r) • z := by
    have h := cross_cross_eq_smul_sub_smul z r z
    rw [hz, dotProduct_comm r z] at h
    rw [← sub_eq_iff_eq_add, ← h]
    rw [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul]
    simp only [proj, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, hv, dotProduct_comm v u]
    module
  unfold z at hz
  refine ⟨?_, (dotProduct_comm ..).trans (dot_self_cross ..), ?_,
    (dotProduct_comm ..).trans (dot_cross_self ..), hz, ?_, ?_, ?_, ?_, ?_, decomp, hu, hv, rfl⟩
  all_goals
    simp only [proj, hz, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hu, hv, dot_self_cross, dot_cross_self, dotProduct_comm v u]
    ring

namespace Adapted

variable (h : Adapted u v x y z t)
include h

lemma length (r : AsymptoticVector3) :
    (1 - t^2)^2 * (r ⬝ᵥ r) =
      (x ⬝ᵥ r)^2 + 2 * t * (x ⬝ᵥ r) * (y ⬝ᵥ r) + (y ⬝ᵥ r)^2 + (1 - t^2) * (z ⬝ᵥ r)^2 := by
  calc
    _ = ((1 - t^2) • r) ⬝ᵥ ((1 - t^2) • r) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    _ = _ := by
      rw [h.decomp]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h.zz, h.uz, h.vz, (dotProduct_comm ..).trans h.uz, (dotProduct_comm ..).trans h.vz,
        h.uu, h.vv, h.uv, (dotProduct_comm ..).trans h.uv]
      ring

lemma contract_mix (a b c d : 𝓡) :
    contract (mix x z a b) (mix y z c d) =
      (1 - t^2)^2 * ((1 + t^2) * a * c - 2 * t * b * d) := by
  rw [mix, twins, add_contract, smul_contract, smul_contract, sub_contract, add_contract]
  simp only [outer_contract, mix_vec, add_dotProduct, smul_dotProduct, smul_eq_mul,
    h.zz, h.yz, (dotProduct_comm ..).trans h.xz, (dotProduct_comm ..).trans h.xy]
  ring

lemma pairing (α β μ ν : 𝓡) :
    (α • x + β • z) ⬝ᵥ (μ • y + ν • z) =
      (1 - t^2) * (β * ν - t * α * μ) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h.xy, h.xz, (dotProduct_comm ..).trans h.yz, h.zz]
  ring

lemma formula (a b c d : 𝓡) (r : AsymptoticVector3) :
    quartic (x ⬝ᵥ r) (y ⬝ᵥ r) (z ⬝ᵥ r) t a b c d =
    (1 - t^2)^2 * symbol r (mix x z a b) (mix y z c d) := by
  rw [symbol, h.contract_mix, mix_vec, mix_vec, h.pairing]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, quartic]
  rw [← h.length]
  exact regroup ..
where
  regroup (x y z α β μ ν k t ρ c : 𝓡) :
      105 * k^2 * (x * α + z * β) * (y * μ + z * ν) -
        60 * (k^2 * ρ) * k * (β * ν - t * α * μ) +
        6 * (k^2 * ρ)^2 * c =
      k^2 * (105 * (α * x + β * z) * (μ * y + ν * z) -
        60 * ρ * (k * (β * ν - t * α * μ)) +
        6 * ρ^2 * (k^2 * c)) := by ring

end Adapted

end

/-!
## Separated coefficients and reachable numerators

Work in one product over all possible samples (lamp pair with the
given geometry, relative position r, tag component). Hence one finite
formula works in every chart, with ordinary finite inks.

S: coefficients generated by the scalar ink colors at either end.
They can always be implemented on a communication (expanding into
several communications as necessary).

Reach: actual sum of numerators, with sign opposite to the physical
kernel; an S-module.
-/

section

open Submodule

/-- One test of the simultaneous identity. Physical displacement r,
source and destination lamps, coordinate k to read from the vector output.
This is purely algebraic: e.g. there is *no* requirement that those lamps
occur together in any actual shot. -/
structure Sample where
  [scale : Scale]
  src : Lamp
  dest : Lamp
  src_OK : src.OK
  dest_OK : dest.OK
  r : AsymptoticVector3
  k : Fin 3

abbrev R := ∀ s : Sample, letI := s.scale; 𝓡
abbrev Vec := ∀ s : Sample, letI := s.scale; AsymptoticVector3
abbrev Mat := ∀ s : Sample, letI := s.scale; AsymptoticMatrix3

def sender (f : Ink) : R := fun s => letI := s.scale; f.eval s.src
def reader (f : Ink) : R := fun s => letI := s.scale; f.eval s.dest

/-- Coefficients generated by sender and reader inks. -/
def S : Subring R := Subring.closure (range sender ∪ range reader)

-- Local shortcuts for typeclass synthesis over the product.
fast_instances R [CommRing, CommSemiring, Semiring, Ring, AddCommGroup, AddCommMonoid]
fast_instances (↥S) [CommRing, CommSemiring, Semiring, Ring, AddCommGroup, AddCommMonoid]

@[reducible] scoped instance (priority := high) : Algebra S R := Algebra.ofSubsemiring S
@[reducible] scoped instance (priority := high) : Module S R := Algebra.toModule
@[reducible] scoped instance (priority := high) : Pow (Submodule S R) ℕ := inferInstance

lemma sender_mem (f : Ink) : sender f ∈ S :=
  Subring.subset_closure (Or.inl ⟨f, rfl⟩)

lemma reader_mem (f : Ink) : reader f ∈ S :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

def std : ℝ →+* R :=
  RingHom.pi fun s => letI := s.scale; fixedHom

def scalar : ℝ →+* S := std.codRestrict S fun a => sender_mem (.const a)

def sym (A B : Mat) : R := fun s =>
  letI := s.scale
  symbol s.r (A s) (B s)

lemma sym_comm (A B) : sym A B = sym B A := by
  funext s
  let := s.scale
  exact symbol_comm ..

lemma sym_add (A B C) : sym A (B + C) = sym A B + sym A C := by
  funext s
  let := s.scale
  exact symbol_add ..

lemma sym_smul (A) (p : R) (B) : sym A (p • B) = p * sym A B := by
  funext s
  let := s.scale
  exact symbol_smul ..

def axis (v : Fin 3 → ℝ) : R := fun s =>
  letI := s.scale
  (fun i => AsymptoticField.fixed (v i)) ⬝ᵥ s.r

def marked (d : Station) : R := fun s =>
  letI := s.scale
  tag d s.k

def send (f : Ink × Ink) : Mat := fun s =>
  letI := s.scale
  s.src.birth (fixed 0) (color s.src f)

def read (d : Station) (f : Ink × Ink) : Mat := fun s =>
  letI := s.scale
  s.dest.birth (fixed d) (color s.dest f)

/-- One numerator in tag coordinate k (opposite sign to the physical kernel). -/
def packet (n : ℕ) (a : Arrow) : R :=
  (axis a.axis)^n * (sym (send a.pre) (read a.dest a.post) * marked a.dest)

def Reach (n : ℕ) (g : R) : Prop :=
  ∃ m : ℕ, ∃ a : Fin m → Arrow, g = ∑ i, packet n (a i)

namespace Reach

variable {n : ℕ} {g h : R}

lemma add (hg : Reach n g) (hh : Reach n h) : Reach n (g + h) := by
  obtain ⟨m, a, rfl⟩ := hg
  obtain ⟨l, b, rfl⟩ := hh
  exact ⟨m + l, Fin.append a b, by rw [Fin.sum_univ_add]; simp⟩

lemma zero : Reach n 0 := ⟨0, Fin.elim0, by simp⟩

lemma scale_sender (f : Ink) (hg : Reach n g) : Reach n (sender f * g) := by
  obtain ⟨m, a, rfl⟩ := hg
  let dye (p : Ink × Ink) := (f.mul p.1, f.mul p.2)
  have e p : send (dye p) = sender f • send p := by
    funext s
    let := s.scale
    exact s.src.birth_smul _ (f.eval s.src) (color s.src p)
  refine ⟨m, fun i => {a i with pre := dye (a i).pre}, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [packet, e]
  rw [sym_comm (_ • _), sym_smul, sym_comm]
  ring

lemma scale_reader (f : Ink) (hg : Reach n g) : Reach n (reader f * g) := by
  obtain ⟨m, a, rfl⟩ := hg
  let dye (p : Ink × Ink) := (f.mul p.1, f.mul p.2)
  have e d p : read d (dye p) = reader f • read d p := by
    funext s
    let := s.scale
    exact s.dest.birth_smul _ (f.eval s.dest) (color s.dest p)
  refine ⟨m, fun i => {a i with post := dye (a i).post}, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [packet, e, sym_smul]
  ring

lemma neg (hg : Reach n g) : Reach n (-g) := by
  have : Reach n (std (-1) * g) := hg.scale_sender (.const (-1))
  simpa using this

lemma scale {p : R} (hp : p ∈ S) (hg : Reach n g) : Reach n (p * g) := by
  induction hp using Subring.closure_induction generalizing g with
  | mem x hx =>
    rcases hx with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact hg.scale_sender f
    · exact hg.scale_reader f
  | zero => rw [zero_mul]; exact zero
  | one => rwa [one_mul]
  | add _ _ _ _ ih jh => rw [add_mul]; exact (ih hg).add (jh hg)
  | neg _ _ ih => rw [neg_mul]; exact (ih hg).neg
  | mul _ _ _ _ ih jh => rw [mul_assoc]; exact ih (jh hg)

end Reach

/-- Sums of packets at order n, closed under ink coefficients. -/
def wire (n : ℕ) : Submodule S R where
  carrier := {g | Reach n g}
  add_mem' := Reach.add
  zero_mem' := Reach.zero
  smul_mem' p _ := Reach.scale p.2

/-! ### Frame and displacement coordinates -/

def component (v : Vec) (i : Fin 3) : R := fun s => v s i

/-- Degree one in the displacement. -/
def forms : Submodule S R := Submodule.span S (range (component Sample.r))

lemma radial_component (i : Fin 3) : component Sample.r i ∈ forms :=
  subset_span ⟨i, rfl⟩

lemma forms_le : forms ≤ Submodule.span S (range axis) := by
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  refine subset_span ⟨Pi.single i 1, ?_⟩
  funext s
  let := s.scale
  have e : (fun j => AsymptoticField.fixed ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)) =
    asymptoticUnitVec i := by
    ext j
    change fixedHom ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = _
    simp [asymptoticUnitVec, Pi.single_apply]
  rw [axis, e]; simp [asymptoticUnitVec, component]

lemma polarized {n : ℕ} {m : R} (hm : m ∈ forms^n)
    (d : Station) (f g : Ink × Ink) :
    m * (sym (send f) (read d g) * marked d) ∈ wire n := by
  have closed : ∀ r, ∀ y ∈ range axis, ∀ x ∈ range axis, std r * y + x ∈ range axis := by
    rintro r _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨r • u + v, ?_⟩
    funext s
    let := s.scale
    have e :
        (fun i => AsymptoticField.fixed ((r • u + v) i)) =
        AsymptoticField.fixed r • (fun i => AsymptoticField.fixed (u i)) +
          (fun i => AsymptoticField.fixed (v i)) := by
      ext i
      change fixedHom (r * u i + v i) = _
      rw [map_add, map_mul]
      rfl
    rw [axis, e, add_dotProduct, smul_dotProduct]
    rfl
  refine mem_test.mp (polar scalar (range_nonempty axis) closed ?_ (stage_le forms_le n hm))
  rintro _ ⟨v, rfl⟩
  change Reach n (packet n ⟨d, v, f, g⟩)
  exact ⟨1, fun _ => ⟨d, v, f, g⟩, by simp⟩

def dot (u v : Vec) : R := fun s => u s ⬝ᵥ v s

lemma dot_eq (u v : Vec) : dot u v = ∑ i, component u i * component v i := by
  funext s
  rw [Finset.sum_apply]
  rfl

def PricedVec (u : Vec) : Prop := ∀ i, component u i ∈ S

lemma PricedVec.dot {u v : Vec} (hu : PricedVec u) (hv : PricedVec v) :
    dot u v ∈ S := by
  rw [dot_eq]
  exact sum_mem fun i _ => S.mul_mem (hu i) (hv i)

lemma PricedVec.add {u v : Vec} (hu : PricedVec u) (hv : PricedVec v) :
    PricedVec (u + v) := fun i => S.add_mem (hu i) (hv i)

lemma PricedVec.smul {u : Vec} (hu : PricedVec u) {a : R} (ha : a ∈ S) :
    PricedVec (a • u) := fun i => S.mul_mem ha (hu i)

lemma PricedVec.proj {u v : Vec} (hu : PricedVec u) (hv : PricedVec v) :
    PricedVec (fun s => letI := s.scale; proj (u s) (v s)) :=
  fun i => S.sub_mem (hv i) (S.mul_mem (hu.dot hv) (hu i))

lemma PricedVec.cross {u v : Vec} (hu : PricedVec u) (hv : PricedVec v) :
    PricedVec (fun s => crossProduct (u s) (v s)) := by
  have h i j := S.sub_mem (S.mul_mem (hu i) (hv j)) (S.mul_mem (hu j) (hv i))
  intro i
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

lemma PricedVec.form {u : Vec} (hu : PricedVec u) : CubeProof.dot u Sample.r ∈ forms := by
  rw [dot_eq]
  exact sum_mem fun i _ => times_mem _ (hu i) (radial_component i)

end

/-!
## Rank for an accessible pair

Past interpolation a pair of station planes becomes accessible:
paired symbol times any cubic lies in the module, for either choice
of modes in each plane. Apply the scalar rank theorem.
-/

section

open Submodule

/-- A station plane at each sample, with certain coordinates in S.
We will obtain all needed coefficients from these by polynomial operations. -/
structure Panel where
  l : ∀ s : Sample, letI := s.scale; Lamp
  axis : Vec
  normal : Vec
  dual : Vec
  paid_n : PricedVec (fun s => letI := s.scale; (l s).n)
  paid_normal : PricedVec normal
  paid_dual : PricedVec dual
  plane : ∀ s : Sample, letI := s.scale; Plane (l s) (axis s) (normal s) (dual s)

namespace Panel

def n (P : Panel) : Vec := fun s => letI := s.scale; (P.l s).n
def D (P : Panel) : Mat := fun s => letI := s.scale; (P.l s).modeD (P.axis s)
def M (P : Panel) : Mat := fun s => letI := s.scale; (P.l s).modeM (P.axis s)

def cosine (P Q : Panel) : S :=
  ⟨dot P.normal Q.normal, P.paid_normal.dot Q.paid_normal⟩

end Panel

def Accessible (P Q : Panel) (N : Submodule S R) : Prop :=
  ∀ A, A = P.D ∨ A = P.M →
  ∀ B, B = Q.D ∨ B = Q.M →
  ∀ m ∈ forms^3, m * sym A B ∈ N

private def adapted (x z : Vec) (a b : R) : Mat :=
  fun s => letI := s.scale; mix (x s) (z s) (a s) (b s)

private lemma Panel.extend (P : Panel) {x z : Vec} (hx : PricedVec x) (hz : PricedVec z)
    (geo : ∀ s,
      x s ⬝ᵥ x s = z s ⬝ᵥ z s ∧ x s ⬝ᵥ z s = 0 ∧
      x s ⬝ᵥ P.normal s = 0 ∧ z s ⬝ᵥ P.normal s = 0)
    {N : Submodule S R} {m : R} {A : Mat}
    {a b : R} (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ B, B = P.D ∨ B = P.M → m * sym A B ∈ N) :
    m * sym A (adapted x z a b) ∈ N := by
  let coeff (v : Vec) : R := fun s =>
    letI := s.scale
    pairM (adapted x z a b s) (P.dual s) (v s)
  have mem {v : Vec} (hv : PricedVec v) : coeff v ∈ S := by
    have e : coeff v = dot P.dual
        ((a * dot x v + b * dot z v) • x + (b * dot x v - a * dot z v) • z) := by
      funext s
      let := s.scale
      exact congrArg (dotProduct (P.dual s)) (mix_vec (x s) (z s) (a s) (b s) (v s))
    rw [e]
    exact P.paid_dual.dot
      ((hx.smul (S.add_mem (S.mul_mem ha (hx.dot hv)) (S.mul_mem hb (hz.dot hv)))).add
       (hz.smul (S.sub_mem (S.mul_mem hb (hx.dot hv)) (S.mul_mem ha (hz.dot hv)))))
  have expansion : adapted x z a b = coeff P.dual • P.D + coeff P.n • P.M := by
    funext s
    let := s.scale
    obtain ⟨xx, xz, xu, zu⟩ := geo s
    exact (P.plane s).span_mix xx xz xu zu (a s) (b s)
  rw [expansion, sym_add, sym_smul, sym_smul, mul_add, mul_left_comm m,
    mul_left_comm m (coeff P.n)]
  exact add_mem (times_mem N (mem P.paid_dual) (h _ (.inl rfl)))
    (times_mem N (mem P.paid_n) (h _ (.inr rfl)))

def rat : ℚ →+* S := scalar.comp (algebraMap ℚ ℝ)

variable {P Q : Panel} {N : Submodule S R} {K : Type} [Field K] {χ : S →+* K}

private lemma rank_coords (access : Accessible P Q N) (hs : Saturated χ N)
    (good : Good (χ.comp rat) (χ (P.cosine Q)))
    {x y z : Vec} (hx : PricedVec x) (hy : PricedVec y) (hz : PricedVec z)
    (g : ∀ s : Sample, letI := s.scale;
      Adapted (P.normal s) (Q.normal s) (x s) (y s) (z s) ((P.cosine Q : R) s)) :
    forms^7 ≤ N := by
  let t := P.cosine Q
  let k := 1 - t^2
  let r := Sample.r
  let X := dot x r
  let Y := dot y r
  let Z := dot z r
  let coords := Submodule.span S {X, Y, Z}
  have hX : X ∈ coords := subset_span (by simp)
  have hY : Y ∈ coords := subset_span (by simp)
  have hZ : Z ∈ coords := subset_span (by simp)
  have forward : coords ≤ forms :=
    span_le.mpr (Set.insert_subset_iff.mpr ⟨hx.form,
      Set.insert_subset_iff.mpr ⟨hy.form, Set.singleton_subset_iff.mpr hz.form⟩⟩)
  have backward : forms ≤ test coords k := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have e : (k : R) * component r i =
        Y * component P.normal i + X * component Q.normal i + Z * component z i := by
      funext s
      let := s.scale
      exact congrFun ((g s).decomp (r s)) i
    refine mem_test.mpr ?_
    rw [mul_comm, e, mul_comm Y, mul_comm X, mul_comm Z]
    exact add_mem (add_mem
      (times_mem _ (P.paid_normal i) hY)
      (times_mem _ (Q.paid_normal i) hX)) (times_mem _ (hz i) hZ)
  have hk : χ k ≠ 0 := good.ne
  refine hs.change hk backward (generic rat hs good ?_)
  intro a ha b hb c hc d hd m hm
  have e : quartic X Y Z t a b c d =
      (k : R)^2 * sym (adapted x z a b) (adapted y z c d) := by
    funext s
    let := s.scale
    exact (g s).formula (a s) (b s) (c s) (d s) (r s)
  rw [e, mul_left_comm]
  refine times_mem N (S.pow_mem k.2 _) ?_
  refine Q.extend hy hz (fun s =>
    letI := s.scale
    ⟨(g s).yy, (g s).yz, (g s).vy, (g s).vz⟩) hc hd ?_
  intro B hB
  rw [sym_comm]
  refine P.extend hx hz (fun s =>
    letI := s.scale
    ⟨(g s).xx, (g s).xz, (g s).ux, (g s).uz⟩) ha hb ?_
  intro A hA
  rw [sym_comm]
  exact access A hA B hB m (stage_le forward 3 hm)

/-- For one accessible pair of panels, get *all* seventh-degree
numerators, assuming saturation at a good angle (good at a field
point of S in the sense of Scalar.lean). -/
lemma Accessible.rank (access : Accessible P Q N) (hs : Saturated χ N)
    (good : Good (χ.comp rat) (χ (P.cosine Q))) :
    forms^7 ≤ N :=
  rank_coords access hs good
    (P.paid_normal.proj Q.paid_normal)
    (Q.paid_normal.proj P.paid_normal)
    (P.paid_normal.cross Q.paid_normal)
    (fun s => by
      let := s.scale
      exact adapted_proj (P.plane s).unit (Q.plane s).unit)

end

end PressureFeedback.PressureLaw.Scatter.CubeProof

end

end OAI.MathematicalPhysics.NavierStokes
