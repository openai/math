module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Chorale

/-! Weighted sum over many coarse torsion points with a gauge. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "pr" => PadicInt.toZModPow
local notation "drop" => gRed p
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

local notation "Pts" => refE.pts Ka

variable (p e) in
/-- All lifts between two levels (also remembers the source labels). -/
structure Choir (t m n : ℕ) {M : Type}
    (y : M → Pts) (wt : M → ℤ_[p]) (b : Oˣ) (I : Type) where
  tail : I → M
  τ : G → Equiv.Perm I
  tail_τ (g i) : tail (τ g i) = tail i
  val : I → Pts
  steady (g i) : gal g • val (τ g i) = val i
  scale (i) : (p.val ^ (n-m)) • val i = y (tail i)
  inj : Injective val
  full (m' : M) (x : Pts) (hx : (p.val ^ (n-m)) • x = y m') :
    ∃ i, tail i = m' ∧ val i = x
  v : I → Oˣ
  tone (i) : t • val i = note p e n (v i).val
  π : Equiv.Perm I
  π_τ (g i) : π (τ g i) = τ g (π i)
  π_wt (i) : wt (tail (π i)) = wt (tail i)
  π_v (i) : redLabel p n (b * v i) = redLabel p n (v (π i))

def chord (b : Oˣ) : ℤ_[p] := 2 - gTrace b.val

variable {B : Rod p e} {t m n : ℕ} {M I : Type}
    {y : M → refE.pts (AlgebraicClosure K)} {wt : M → ℤ_[p]}
    {b : (Gauss ℤ_[p])ˣ}

lemma star_eq_inv {b : Oˣ} (hb : gN b = 1) : star b.val = b⁻¹.val := by
  apply b.isUnit.mul_right_inj.mp
  rw [← gN_in, ← val_gN, hb]
  simp

lemma chord_cast (hb : gN b = 1) :
    algebraMap _ O (chord b) = 2 - (b.val + b⁻¹.val) := by
  rw [chord, map_sub, map_ofNat, gTrace_in, star_eq_inv hb]

namespace Choir

variable (C : Choir p e t m n y wt b I)

def cast (j : M) :
    {i // C.tail i = j} ≃ {x : Pts // (p.val ^ (n-m)) • x = y j} :=
  Equiv.ofBijective (fun i => ⟨C.val i.val, by rw [C.scale, i.property]⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (C.inj (congrArg Subtype.val h))
    · intro x
      obtain ⟨i,e,h⟩ := C.full j x.val x.property
      exact ⟨⟨i,e⟩, Subtype.ext h⟩)

def upper (j : M) (g : G) : Equiv.Perm {i // C.tail i = j} :=
  (C.τ g).subtypeEquiv (fun i => by rw [C.tail_τ])

variable (B) in
include B in
lemma relabel (g : G) (i : I) :
    drop n (β g * (C.v (C.τ g i)).val) = drop n (C.v i).val := by
  apply (note_inj p e n).mp
  rw [← gal_note p e (B.fixes g), ← C.tone, smul_comm, C.steady, C.tone]

def key (a : Beat B) (h : ℕ) (g : G) (i : I) : ZMod (p.val ^ h) :=
  pr h (wt (C.tail i)) * a.key t h g (C.v i)

def gated (U : Score B) (i : I) : Ka :=
  U.val (C.val i) ^ 2 / (U.val (C.val (C.π i)) * U.val (C.val (C.π.symm i)))

lemma key_add (a : Beat B) {h : ℕ} (hn : h ≤ n) (g f : G) (i : I) :
    C.key a h (g*f) i = C.key a h g i + C.key a h f (C.τ g i) := by
  have he := C.relabel B g i
  simp only [key, C.tail_τ]
  rw [a.key_mul t h (u := C.v (C.τ g i)) (drop_lower hn
      (by rw [map_mul, he, ← map_mul])), mul_add]

lemma key_gauge (a : Beat B) {h : ℕ} (hn : h ≤ n) (hb : gN b = 1) (g : G) (i : I) :
    2 * C.key a h g i - C.key a h g (C.π i) - C.key a h g (C.π.symm i) =
      pr h (chord b) * C.key a h g i := by
  have hw := C.π_wt (C.π.symm i)
  rw [Equiv.apply_symm_apply] at hw
  have aux (z : Oˣ) (j) (hz : redLabel p n z = redLabel p n (C.v j)) :
      a.key t h g (C.v j) = a.key t h g z :=
    (a.key_congr t h (drop_lower hn (by
      rw [map_mul, (show drop n z.val = drop n (C.v j).val from congrArg Units.val hz), ← map_mul])) g).symm

  have hz : redLabel p n (b⁻¹ * C.v i) = redLabel p n (C.v (C.π.symm i)) := by
    have hh := C.π_v (C.π.symm i)
    rw [Equiv.apply_symm_apply] at hh
    rw [map_mul, ← hh, ← map_mul, inv_mul_cancel_left]
  simp only [key, ← hw, C.π_wt, aux _ _ (C.π_v i), aux _ _ hz]
  rw [mul_left_comm, ← mul_sub, ← mul_sub, mul_left_comm (pr h (chord b))]
  congr 1
  simp only [Beat.key, mul_inv_rev, inv_inv, Units.val_mul]
  rw [two_mul, ← map_add, ← map_sub, ← map_sub, ← map_mul]
  rw [← map_add, ← map_sub, ← map_sub, ← smul_eq_mul (chord b), ← map_smul,
      Algebra.smul_def, chord_cast hb]
  congr 2
  ring

end Choir

theorem choir [Finite M] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (U : Score B) (a : Beat B) (hq : U.Quiet a)
    (hy : ∀ i, U.modulus • y i ∉ B.H) (hf : ∀ g : G, ∀ i, gal g • y i = y i)
    {d : ℕ} (hd : 0 < d) (hy' : ∀ i, d • y i = 0)
    {D : M → K} (hD : ∀ i, U.HasRate (y i) a (D i))
    (t h m : ℕ) (wt : M → ℤ_[p]) (hb : gN b = 1) :
    ∀ᶠ n in atTop, ∀ {I : Type} [Finite I] (C : Choir p e t m n y wt b I),
      Echoes e C.τ (C.gated U) (C.key a h)
        (QModZ.ofPadic (-(chord b : ℚ_[p]) *
          (∑ᶠ i, (wt i : ℚ_[p]) * Algebra.trace ℚ_[p] K (D i)) /
            (p.val : ℚ_[p])^m / (p.val : ℚ_[p])^h)) := by
  filter_upwards [eventually_ge_atTop h, eventually_all.mpr fun i =>
    U.recital a hq (hy i) (fun g => hf g i) hd (hy' i) (hD i) t h m] with n hn ans
  intro I _ C
  have far (i) : U.modulus • C.val i ∉ B.H := fun hh =>
    hy (C.tail i) (by rw [← C.scale, smul_comm]; exact B.H.nsmul_mem hh _)
  refine echoes_gauge (a := fun i => U.val (C.val i)) C.π C.π_τ
    (fun g i => by rw [U.gal_eq g (far _), C.steady])
    (fun i => norm_ne_zero_iff.mp (ne_zero_of_eq_one (U.unit (far i))))
    (fun i => (a.key_lc t h (C.v i)).comp _) (C.key_add a hn) ?_
  simp only [C.key_gauge a hn hb]
  let w (j : M) := (wt j : ℚ_[p]) * (-(Algebra.trace ℚ_[p] K (D j)) /
      (p.val : ℚ_[p])^m / (p.val : ℚ_[p])^h)
  have lhs :
      -(chord b : ℚ_[p]) * (∑ᶠ i, (wt i : ℚ_[p]) * Algebra.trace ℚ_[p] K (D i)) /
        (p.val : ℚ_[p])^m / (p.val : ℚ_[p])^h = (chord b : ℚ_[p]) * ∑ᶠ i, w i := by
    let := Fintype.ofFinite M
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold w
    ring
  rw [lhs]
  apply Echoes.scale
  let := Fintype.ofFinite M
  rw [finsum_eq_sum_of_fintype, map_sum, ← finsum_eq_sum_of_fintype]
  refine echoes_fiber C.tail C.upper (fun _ _ _ => rfl) _ fun j => ?_
  have e₁ (i : {i // C.tail i = j}) : C.tail i.val = j := i.property
  simp only [Choir.key, e₁]
  exact Echoes.scale (wt j) (ans j (C.cast j) (C.upper j) (fun g i => C.steady g i.val)
    (fun i => C.v i.val) (fun i => C.tone i.val))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
