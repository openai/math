module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.CubeProof.PairRank


open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw.Scatter.CubeProof

open Set AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## The five stations

A true station is labelled (1, d); its tag is the Veronese (1, d, d²).
The degree≤2 read modes times degree-two tag are forms of degree≤4.
Thus the five stations grant access for any station coordinates in S.
-/

section

open Submodule

def slot (i : Fin 3) : R := fun s => letI := s.scale; asymptoticUnitVec i s.k

def stamp (a b : R) : R := a^2 * slot 0 + (a * b) * slot 1 + b^2 * slot 2

lemma stamp_marked (d : Station) : stamp 1 d.val = marked d := by
  funext s
  let := s.scale
  change (1 : 𝓡)^2 * asymptoticUnitVec 0 s.k + (1 * d.val) *
    asymptoticUnitVec 1 s.k + (d.val : 𝓡)^2 * asymptoticUnitVec 2 s.k = tag d s.k
  generalize s.k = k
  fin_cases k <;> simp [asymptoticUnitVec, tag]

lemma stamp_binary : Binary 2 stamp :=
  Binary.quad _ _ _ fun _ _ => rfl

def emit : Panel where
  l := Sample.src
  axis s := letI := s.scale; fixed 0
  normal s := letI := s.scale; s.src.q
  dual s := letI := s.scale; s.src.size⁻¹ • s.src.p
  paid_n i := sender_mem (.n i)
  paid_normal i := sender_mem (.q i)
  paid_dual i := S.mul_mem (sender_mem .recip) (sender_mem (.p i))
  plane s := by let := s.scale; exact source_plane s.src_OK

def address (a b : R) : Vec := fun s =>
  letI := s.scale
  a s • asymptoticUnitVec 0 + b s • asymptoticUnitVec 1

def firstMode (a b : R) : Mat := fun s =>
  letI := s.scale
  s.dest.modeD (address a b s)

def secondMode (a b : R) : Mat := fun s =>
  letI := s.scale
  s.dest.modeM (address a b s)

lemma binary_first (A : Mat) : Binary 2 (fun a b => sym A (firstMode a b)) := by
  let d (i : Fin 3) : Mat := fun s => letI := s.scale; s.dest.modeD (asymptoticUnitVec i)
  let b : Mat := fun s => letI := s.scale; s.dest.crossD (asymptoticUnitVec 0) (asymptoticUnitVec 1)
  refine Binary.quad (sym A (d 0)) (sym A b) (sym A (d 1)) ?_
  intro x y
  rw [← sym_smul, ← sym_smul, ← sym_smul, ← sym_add, ← sym_add]
  refine congrArg (sym A) ?_
  funext s
  let := s.scale
  exact s.dest.modeD_biform (asymptoticUnitVec 0) (asymptoticUnitVec 1) (x s) (y s)

lemma binary_second (A : Mat) : Binary 1 (fun a b => sym A (secondMode a b)) := by
  let m (i : Fin 3) : Mat := fun s => letI := s.scale; s.dest.modeM (asymptoticUnitVec i)
  refine Binary.linear (sym A (m 0)) (sym A (m 1)) ?_
  intro x y
  rw [← sym_smul, ← sym_smul, ← sym_add]
  refine congrArg (sym A) ?_
  funext s
  let := s.scale
  exact s.dest.modeM_biform (asymptoticUnitVec 0) (asymptoticUnitVec 1) (x s) (y s)

lemma address_station (d : Station) (s : Sample) :
    address 1 d.val s = (letI := s.scale; fixed d) := by
  let := s.scale
  rw [Lamp.station_eq, address]
  change (1 : 𝓡) • asymptoticUnitVec 0 + _ = _
  rw [one_smul]; rfl

private lemma color_D [Scale] (l : Lamp) (u : AsymptoticVector3) :
    l.modeD u = l.birth u (color l (.const 1, .const 0)) := by
  change _ = fixedHom (1 : ℝ) • _ + fixedHom (0 : ℝ) • _
  rw [map_one, map_zero, one_smul, zero_smul, add_zero]

private lemma color_M [Scale] (l : Lamp) (u : AsymptoticVector3) :
    l.modeM u = l.birth u (color l (.const 0, .const 1)) := by
  change _ = fixedHom (0 : ℝ) • _ + fixedHom (1 : ℝ) • _
  rw [map_one, map_zero, one_smul, zero_smul, zero_add]

lemma emit_send {A} (h : A = emit.D ∨ A = emit.M) : ∃ f, A = send f := by
  rcases h with rfl | rfl
  · refine ⟨(.const 1, .const 0), ?_⟩
    funext s
    let := s.scale
    exact color_D s.src (fixed 0)
  · refine ⟨(.const 0, .const 1), ?_⟩
    funext s
    let := s.scale
    exact color_M s.src (fixed 0)

lemma first_read (d : Station) : firstMode 1 d.val = read d (.const 1, .const 0) := by
  funext s
  let := s.scale
  rw [firstMode, address_station]
  exact color_D s.dest _

lemma second_read (d : Station) : secondMode 1 d.val = read d (.const 0, .const 1) := by
  funext s
  let := s.scale
  rw [secondMode, address_station]
  exact color_M s.dest _

/-- A module containing all true station packets with cubic factors. -/
def Receives (N : Submodule S R) : Prop :=
  ∀ m ∈ forms^3, ∀ d f g, m * (sym (send f) (read d g) * marked d) ∈ N

variable {N : Submodule S R}

lemma Receives.interpolate (h : Receives N)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S)
    {A B : Mat} (hA : A = emit.D ∨ A = emit.M)
    (hB : B = firstMode a b ∨ B = secondMode a b)
    {m : R} (hm : m ∈ forms^3) :
    m * sym A B ∈ test N (stamp a b) := by
  rw [mem_test, mul_assoc, mul_comm, ← mem_test]
  obtain ⟨f, rfl⟩ := emit_send hA
  rcases hB with rfl | rfl
  · refine ((binary_first _).mul stamp_binary).fill scalar (by decide) ?_ ha hb
    intro i
    rw [stamp_marked, first_read, mem_test, mul_comm]
    exact h _ hm _ _ _
  · refine ((binary_second _).mul stamp_binary).fill scalar (by decide) ?_ ha hb
    intro i
    rw [stamp_marked, second_read, mem_test, mul_comm]
    exact h _ hm _ _ _

/-! ### Sample the fake unit circle -/

def tan₁ : Vec := fun s => letI := s.scale; s.dest.p
def tan₂ : Vec := fun s => letI := s.scale; s.dest.q
def dual (i : Fin 3) : Vec := fun s => letI := s.scale; s.dest.dualW i

lemma paid₁ : PricedVec tan₁ := fun i => reader_mem (.p i)
lemma paid₂ : PricedVec tan₂ := fun i => reader_mem (.q i)
lemma paid_dual (i) : PricedVec (dual i) := fun j => reader_mem (.dual i j)

def ray (a b : R) : Vec := a • tan₁ + b • tan₂

lemma paid_ray {a b : R} (ha : a ∈ S) (hb : b ∈ S) : PricedVec (ray a b) :=
  (paid₁.smul ha).add (paid₂.smul hb)

lemma dot_ray (v : Vec) (a b) :
    dot v (ray a b) = a * dot v tan₁ + b * dot v tan₂ := by
  funext s
  change v s ⬝ᵥ (a s • tan₁ s + b s • tan₂ s) = _
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl

/-- In normalized tangent coordinates, station coordinates are
`dot (dual 0) (ray a b)`, `dot (dual 1) (ray a b)`. -/
def imprint (a b : R) : R :=
  stamp (dot (dual 0) (ray a b)) (dot (dual 1) (ray a b))

lemma imprint_binary : Binary 2 imprint := by
  let x := dot (dual 0) tan₁
  let y := dot (dual 1) tan₁
  let z := dot (dual 0) tan₂
  let w := dot (dual 1) tan₂
  refine Binary.quad (stamp x y)
    (2 * x * z * slot 0 + (x * w + y * z) * slot 1 + 2 * y * w * slot 2) (stamp z w) ?_
  intro a b
  rw [imprint, dot_ray, dot_ray]
  change stamp (a * x + b * z) (a * y + b * w) = _
  unfold stamp
  ring

lemma imprint_scaled (p q : R) : imprint p (p * q) = p^2 * imprint 1 q := by
  obtain ⟨c, h⟩ := imprint_binary
  rw [h, h, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num
  ring

lemma imprint_surj {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, imprint x y = stamp a b := by
  let w (i) : Vec := fun s => letI := s.scale; s.dest.w (asymptoticUnitVec i)
  have paid i : PricedVec (w i) := fun j => reader_mem (.w i j)
  let v := a • w 0 + b • w 1
  have pv := ((paid 0).smul ha).add ((paid 1).smul hb)
  let x := dot tan₁ v
  let y := dot tan₂ v
  have e : ray x y = v := by
    funext s
    let := s.scale
    have hn : s.dest.n ⬝ᵥ v s = 0 := by
      rw [dotProduct_comm]
      change (a s • s.dest.w (asymptoticUnitVec 0) + b s • s.dest.w (asymptoticUnitVec 1)) ⬝ᵥ _ = 0
      simp [Lamp.w_dot_n]
    have q := triple_expansion s.dest_OK.basis_p (v s)
    rw [hn, zero_smul, add_zero] at q
    exact q
  refine ⟨x, paid₁.dot pv, y, paid₂.dot pv, ?_⟩
  rw [imprint, e]
  congr 1
  all_goals
    funext s
    let := s.scale
    change s.dest.dualW _ ⬝ᵥ
      (a s • s.dest.w (asymptoticUnitVec 0) + b s • s.dest.w (asymptoticUnitVec 1)) = _
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
      s.dest_OK.dual_w _ (by decide), s.dest_OK.dual_w _ (by decide)]
    simp

def target {a b : R} (ha : a ∈ S) (hb : b ∈ S) (h : a^2 + b^2 = 1) : Panel where
  l := Sample.dest
  axis := address (dot (dual 0) (ray a b)) (dot (dual 1) (ray a b))
  normal := ray (-b) a
  dual := ray a b
  paid_n i := reader_mem (.n i)
  paid_normal := paid_ray (S.neg_mem hb) ha
  paid_dual := paid_ray ha hb
  plane s := by
    let := s.scale
    exact target_plane s.dest_OK (a := a s) (b := b s) (congrFun h s)

lemma Receives.access (h : Receives N)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a^2 + b^2 = 1) :
    Accessible emit (target ha hb hab) (test N (imprint a b)) :=
  fun _ hA _ hB _ hm =>
    h.interpolate ((paid_dual 0).dot (paid_ray ha hb))
      ((paid_dual 1).dot (paid_ray ha hb)) hA hB hm

variable {K : Type} [Field K] {χ : S →+* K}

/-- Choose three transverse fake receivers after passing to the field;
interpolate back now that degree-seven generation leaves just the tag. -/
lemma Receives.imprints (h : Receives N) (hs : Saturated χ N)
    {g : R} (hg : g ∈ forms^7) {x y : R} (hx : x ∈ S) (hy : y ∈ S) :
    imprint x y * g ∈ N := by
  let u : S := ⟨_, emit.paid_normal.dot paid₂⟩
  let v : S := ⟨_, emit.paid_normal.dot paid₁⟩
  obtain ⟨s, inj, good⟩ := slopes (χ.comp rat) (χ.comp scalar) (χ u) (χ (-v))
  refine mem_test.mp (imprint_binary.extend scalar inj (fun i => ?_) hx hy)
  let p := weight (s i)
  let a := std p
  let b := a * std (s i)
  have ha : a ∈ S := (scalar p).2
  have hb : b ∈ S := S.mul_mem ha (scalar (s i)).2
  have hab : a^2 + b^2 = 1 := by
    have e : p^2 + (p * s i)^2 = 1 := by
      rw [mul_pow, ← mul_one_add]
      exact weight_eq _
    simpa using congrArg std e
  have angle : emit.cosine (target ha hb hab) =
      scalar p * (u + scalar (s i) * -v) := by
    apply Subtype.ext
    change dot emit.normal (ray (-b) a) =
      a * (dot emit.normal tan₂ + std (s i) * -dot emit.normal tan₁)
    rw [dot_ray]
    dsimp only [b]
    ring
  have ok : Good (χ.comp rat) (χ (emit.cosine (target ha hb hab))) := by
    rw [angle, map_mul, map_add, map_mul]
    exact good i
  have member := mem_test.mp ((h.access ha hb hab).rank (hs.test _) ok hg)
  refine cancel scalar (r := p^2) (pow_ne_zero _ (weight_pos _).ne') ?_
  change std (p^2) * imprint 1 (std (s i)) ∈ test N g
  rw [map_pow, ← imprint_scaled, mem_test, mul_comm]
  exact member

lemma Receives.stamps (h : Receives N)
    {g : R} (hg : g ∈ forms^7) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    stamp a b * g ∈ N := by
  obtain ⟨x, hx, y, hy, e⟩ := imprint_surj ha hb
  rw [← e]
  exact of_saturated fun _ _ _ M hs le =>
    have r : Receives M := fun m hm d f f' => le (h m hm d f f')
    r.imprints hs hg hx hy

lemma Receives.slots (h : Receives N) {g : R} (hg : g ∈ forms^7) (i : Fin 3) :
    g * slot i ∈ N := by
  have x := h.stamps hg S.one_mem S.zero_mem
  have y := h.stamps hg S.zero_mem S.one_mem
  have z := h.stamps hg S.one_mem S.one_mem
  simp only [stamp, one_pow, zero_pow
    (by decide : 2 ≠ 0), one_mul, zero_mul, zero_add, add_zero] at x y z
  rw [mul_comm]
  fin_cases i
  · exact x
  · rw [add_mul, add_mul] at z
    simpa using sub_mem (sub_mem z y) x
  · exact y

end

/-!
## Conclusion

An exact polynomial identity, before any cutoffs or integration.
-/

section

open Submodule

@[expose] public section
variable [Scale]

def direction (a : Arrow) : AsymptoticVector3 := fun i => AsymptoticField.fixed (a.axis i)
def transmit (l : Lamp) (a : Arrow) := l.birth (fixed 0) (color l a.pre)
def receive (l : Lamp) (a : Arrow) := l.birth (fixed a.dest) (color l a.post)

/-- Numerator of the desired operator. -/
def desired (r : AsymptoticVector3) : Tone → 𝓡
  | .potential => (r ⬝ᵥ r)^4
  | .gradient i => -(r i * (r ⬝ᵥ r)^3)
end

/-- Universal numerator identity. Arrows are fixed before seeing the
lamps or displacement; components of identity are the tests in Sample. -/
@[expose] public def Identity (b : Tone) (k : Fin 3) {n : ℕ} (a : Fin n → Arrow) : Prop :=
  ∀ [Scale] (r : AsymptoticVector3) (l L : Lamp), l.OK → L.OK →
    desired r b • asymptoticUnitVec k =
      -∑ i, ((direction (a i) ⬝ᵥ r)^b.order *
        symbol r (transmit l (a i)) (receive L (a i))) • tag (a i).dest

private lemma degree_three : Receives (wire 3) :=
  fun _ hm => polarized hm

private lemma degree_four {p : R} (hp : p ∈ forms) : Receives (test (wire 4) p) := by
  intro m hm d f g
  rw [mem_test, mul_right_comm]
  exact polarized (grade_mul hm (show p ∈ forms^1 by rwa [pow_one])) d f g

private def rho := dot Sample.r Sample.r

private lemma seventh (i : Fin 3) :
    component Sample.r i * rho^3 ∈ forms^7 := by
  rw [rho, dot_eq]
  exact homogeneous _ radial_component i
where
  homogeneous {A : Type} [CommRing A] {s : Subring A} {L : Submodule s A}
      (v : Fin 3 → A) (h : ∀ j, v j ∈ L) (j : Fin 3) :
      v j * (∑ i, v i * v i)^3 ∈ L^7 := by
    have e : ∑ i, v i * v i ∈ L^2 := by
      rw [sq]
      exact sum_mem fun i _ => mul_mem_mul (h i) (h i)
    rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, pow_succ' L, pow_mul]
    exact mul_mem_mul (h j) (pow_mem_pow _ e 3)

private lemma arrived (b : Tone) (k : Fin 3) :
    (fun s : Sample => letI := s.scale; desired s.r b) * slot k ∈ wire b.order := by
  cases b with
  | gradient i =>
    change -(component Sample.r i * rho^3) * slot k ∈ wire 3
    rw [neg_mul]
    exact neg_mem (degree_three.slots (seventh i) k)
  | potential =>
    change rho^4 * slot k ∈ wire 4
    have e : rho^4 = ∑ i, component Sample.r i * component Sample.r i * rho^3 := by
      rw [pow_succ', ← Finset.sum_mul, ← dot_eq]
      rfl
    rw [e, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [mul_assoc (component _ i) _ (rho^3), mul_assoc, mul_comm, ← mem_test]
    exact (degree_four (radial_component i)).slots (seventh i) k

public theorem identity (b : Tone) (k : Fin 3) :
    ∃ n, ∃ a : Fin n → Arrow, Identity b k a := by
  obtain ⟨n, a, h⟩ := neg_mem (arrived b k)
  have point := fun s => (congrFun h s).trans (Finset.sum_apply ..)
  refine ⟨n, a, ?_⟩
  intro _ r l L hl hL
  rw [← neg_eq_iff_eq_neg]
  funext j
  let s : Sample := {src := l, dest := L, src_OK := hl, dest_OK := hL, r := r, k := j}
  refine (point s).trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rfl

end

end PressureFeedback.PressureLaw.Scatter.CubeProof

end

end OAI.MathematicalPhysics.NavierStokes
