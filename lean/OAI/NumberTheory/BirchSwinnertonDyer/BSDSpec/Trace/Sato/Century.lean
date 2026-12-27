module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Compatible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# Rationality for a pair of tensors

`Shell.pairing` gives rationality of contractions through Frobenius given
two rational tensors which are both eigen at a single place on an open subgroup.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD _root_.Matrix Matrix Filter Abelian Common
open scoped Kronecker Topology
variable {K : Type} [Field K] [NumberField K] [Places K]
  {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {j : Galois K →* Galois ℚ} {idle : Set (Galois K)}
  {V : Stack (Galois K) n} {U : Stack (Galois K) m}

namespace Century

open P3 P4

/-! ## On word spaces -/

variable (W Y : WW Unit)

omit [NumberField K] [Places K] in
/-- Lift fixed integral tensors. -/
lemma across (ho : IsOpenMap j) (L : Matrix Y.ι W.ι ℤ)
    (h : ∀ᶠ g in 𝓝 1,
      (canvas Y little (j g)).val * L.castInt ℂ =
      L.castInt ℂ * (canvas W little (j g)).val) :
    ∃ a : Coeff.GeoMap W.coeff Y.coeff, a.matrix = L := by
  refine W.global_tensor Y little.ℓ L ?_
  rw [← map_one j]
  refine (ho.nhds_le 1) ?_
  rw [mem_map]
  filter_upwards [h] with g hg
  apply Matrix.map_injective (inj_z little)
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, z_cast]
  exact hg

variable {W Y}

lemma unit (c g) : (canvas (1 : WW Unit) c g).val = 1 :=
  Matrix.map_one c.z (_root_.map_zero _) (_root_.map_one _)

def dualMove (V : Stack (Galois K) n) (U : Stack (Galois K) m)
    (c : View) (a b : Galois K) :=
  (V c a).val ⊗ₖ (U c b).val

omit [NumberField K] [Places K] in
lemma move_left (c a) : dualMove V U c a 1 = (V c a).val ⊗ₖ 1 := by simp [dualMove]

def Moves (L : Matrix n Unit ℤ) (N : Matrix Unit n ℤ)
    (M : Matrix n n ℂ) (k : ℂ) : Prop :=
  M * L.castInt ℂ = k • L.castInt ℂ ∧
  N.castInt ℂ * M = k • N.castInt ℂ

def Seed (V : Stack (Galois K) n) (U : Stack (Galois K) m)
    (L : Matrix (n × m) Unit ℤ) (N : Matrix Unit (n × m) ℤ)
    (κ : Galois K → ℂ) : Prop :=
  ∀ᶠ g in 𝓝 1, Moves L N (dualMove V U little g g) (κ g)

def Good (V : Stack (Galois K) n) (U : Stack (Galois K) m)
    (v : FPlace K) (r : ℕ)
    (L : Matrix (n × m) Unit ℤ) (N : Matrix Unit (n × m) ℤ) :=
  ∃ z : ℤ, ∀ c : View, c.ℓ ≠ v.p →
    (N.castInt ℂ * (dualMove V U c (v.arithFrob ^ r) 1 * L.castInt ℂ)) () () = z

abbrev board (j : Galois K →* Galois ℚ) (W : WW Unit) := (canvas W).pull j

omit [NumberField K] [Places K] in
lemma canvas_move (W Y : WW Unit) (c g) :
    (canvas (W * Y) c (j g)).val = dualMove (board j W) (board j Y) c g g := by
  change ((canvas (W * Y)).pull j c g).val = _
  rw [canvas_product]
  rfl

omit [NumberField K] [Places K] in
lemma canvas_left (W Y : WW Unit) (c g) :
    ((W.coeff.act c.ℓ (j g)) ⊗ₖ 1).map c.z = dualMove (board j W) (board j Y) c g 1 := by
  rw [move_left]
  change _ = ((W.coeff.act _ _).map c.z) ⊗ₖ 1
  ext
  simp [Matrix.one_apply, apply_ite c.z]

lemma canvas_pair (route : Mark.Route j) (ho : IsOpenMap j)
    (v : FPlace K) (r : ℕ) (pos : 0 < r)
    (pw : W.All (fun a _ => a.neg = false))
    {L : Matrix (W.ι × Y.ι) Unit ℤ} {N : Matrix Unit (W.ι × Y.ι) ℤ}
    (hL : Seed (board j W) (board j Y) L N (fun _ => 1))
    (guard : ∀ c : View, c.ℓ ≠ v.p → ∀ g ∈ v.inertia,
      Moves L N (dualMove (board j W) (board j Y) c g 1) 1) :
    Good (board j W) (board j Y) v r L N := by
  obtain ⟨h, w, deg, elem, inert⟩ := route v r pos
  obtain ⟨a, ha⟩ := across 1 (W*Y) ho L (hL.mono fun g hg => by
    rw [canvas_move, hg.1, one_smul, unit, Matrix.mul_one])
  obtain ⟨b, hb⟩ := across (W*Y) 1 ho N (hL.mono fun g hg => by
    rw [canvas_move, hg.2, one_smul, unit, Matrix.one_mul])
  let H : OpenSubgroup (Galois ℚ) := ⟨(⊤ : Subgroup (Galois K)).map j, ho _ isOpen_univ⟩
  refine Exists.imp ?_ (W.pair_frob Y pw v.p H h w deg _ elem ⟨_, trivial, rfl⟩ a b ?_)
  · intro z hz c ne
    have e := hz c.ℓ ne
    rw [ha,hb] at e
    rw [← map_intCast c.z z, ← e, ← Matrix.map_apply (f := c.z), Matrix.map_mul,Matrix.map_mul,
      z_cast,z_cast,canvas_left W Y]
  · rintro ℓ ne i hi _ ⟨g, _, rfl⟩ hg
    let c := View.choose ℓ
    obtain ⟨d,e⟩ := guard c ne g (inert i hi g hg)
    rw [show ℓ = c.ℓ from rfl, ha, hb]
    constructor <;> apply Matrix.map_injective (inj_z c) <;> dsimp only
    · rw [Matrix.map_mul, z_cast, canvas_left W Y, d, one_smul]
    · rw [Matrix.map_mul, z_cast, canvas_left W Y, e, one_smul]

/-! ## Packing into sockets -/

lemma sockets (route : Mark.Route j) (ho : IsOpenMap j)
    (v : FPlace K) (r : ℕ) (pos : 0 < r)
    (unram : ∀ c : View, c.ℓ ≠ v.p → v.inertia ≤ (V c).ker)
    (pw : W.All (fun a _ => a.neg = false))
    (s : Socket V (board j W)) (t : Socket U (board j Y))
    {L : Matrix (n × m) Unit ℤ} {N : Matrix Unit (n × m) ℤ}
    (hs : Seed V U L N (fun _ => 1)) :
    Good V U v r L N := by
  let p := s.product t
  let D := dualMove (board j W) (board j Y)
  have sub (c g h) : D c g h * p.i.castInt ℂ = p.i.castInt ℂ * dualMove V U c g h := by
    unfold D dualMove
    rw [show p.i = s.i ⊗ₖ t.i from rfl, castInt_kronecker, ← mul_kronecker_mul,
        s.sub, t.sub, mul_kronecker_mul]
  have quo (c g h) : p.r.castInt ℂ * D c g h = dualMove V U c g h * p.r.castInt ℂ := by
    unfold D dualMove
    rw [show p.r = s.r ⊗ₖ t.r from rfl, castInt_kronecker, ← mul_kronecker_mul,
        ← s.quo, ← t.quo, mul_kronecker_mul]
  have move (c g h) (e : Moves L N (dualMove V U c g h) 1) :
      Moves (p.i * L) (N * p.r) (D c g h) 1 := by
    constructor
    · rw [castInt_mul, ← Matrix.mul_assoc, sub, Matrix.mul_assoc, e.1, one_smul, one_smul]
    · rw [castInt_mul, Matrix.mul_assoc, quo, ← Matrix.mul_assoc, e.2, one_smul, one_smul]
  refine Exists.imp ?_ (canvas_pair (Y := Y) route ho v r pos pw
    (hs.mono fun g e => move _ _ _ e) ?_)
  · intro z hz c ne
    rw [← hz c ne, castInt_mul, castInt_mul, ← Matrix.mul_assoc (D _ _ _), sub,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (p.r.castInt ℂ), p.cancel,
      Matrix.one_mul]
  · intro c ne g hg
    apply move
    rw [move_left, show V c g = 1 from unram c ne hg]
    simp [Moves]

/-! ## Tate untwist -/

def T : WW Unit := (.atom (.plus Primary.tate) () : WW Unit).dual

abbrev χ (g : Galois ℚ) : ℂ := cyclo ℚ little.ℓ g

lemma Tate (g) :
    (canvas T little g).val () () = χ (g⁻¹) := by
  unfold T
  rw [val_canvas, Matrix.map_apply, WW.coeff_act_dual]
  change little.z (Coeff.tate.act _ g⁻¹ () ()) = _
  rw [Coeff.tate_act_apply]
  rfl

omit [NumberField K] [Places K] in
lemma untwist (h : Bare j U) (d : ℕ) :
    ∃ (Y : WW Unit) (B : Stack (Galois K) m),
      Nonempty (Socket B (board j Y)) ∧
      ∀ g, (B little g).val = (χ ((j g)⁻¹)) ^ d • (U little g).val := by
  induction d with
  | zero =>
    obtain ⟨Y,_,s⟩ := h
    exact ⟨Y,U,s,by simp⟩
  | succ d ih =>
    obtain ⟨Y,B,⟨t⟩,f⟩ := ih
    refine ⟨Y*T, fun c => relabel (Equiv.prodPUnit _) (kron (B c) (board j T c)), ?_, ?_⟩
    · unfold board
      rw [canvas_product]
      exact ⟨(t.product (Socket.same _)).reindex _⟩
    · intro g
      rw [val_relabel,val_kron,f]
      ext i k
      change (χ ((j g)⁻¹) ^ d * (U little g).val i k) * (canvas T little (j g)).val () () =
        χ ((j g)⁻¹) ^ (d+1) * (U little g).val i k
      rw [Tate]
      ring

lemma bare (hv : Bare j V) (hu : Bare j U) (route : Mark.Route j) (ho : IsOpenMap j)
    (v : FPlace K) (r : ℕ) (pos : 0 < r)
    (unram : ∀ c : View, c.ℓ ≠ v.p → v.inertia ≤ (V c).ker)
    {L : Matrix (n × m) Unit ℤ} {N : Matrix Unit (n × m) ℤ}
    (d : ℕ) (hs : Seed V U L N (fun g => χ (j g) ^ d)) :
    Good V U v r L N := by
  obtain ⟨Y,B,⟨t⟩,f⟩ := untwist hu d
  obtain ⟨W,pw,⟨s⟩⟩ := hv
  have : Seed V B L N (fun _ => 1) := by
    filter_upwards [hs] with g e
    have val : χ ((j g)⁻¹) ^ d * χ (j g) ^ d = 1 := by
      rw [← mul_pow, χ, χ, ← map_mul, inv_mul_cancel, map_one, one_pow]
    have mat : dualMove V B little g g =
        χ ((j g)⁻¹) ^ d • dualMove V U little g g := by
      unfold dualMove
      rw [f, kronecker_smul]
    rw [mat]
    constructor
    · rw [Matrix.smul_mul, e.1, smul_smul, val]
    · rw [Matrix.mul_smul, e.2, smul_smul, val]
  simpa only [Good,move_left] using sockets route ho v r pos unram pw s t this

/-! ## Shells -/

lemma shell (s : Shell j idle V) (t : Shell j idle U)
    (route : Mark.Route j) (ho : IsOpenMap j)
    (v : FPlace K) (r : ℕ)
    (unram : ∀ c : View, c.ℓ ≠ v.p → v.inertia ≤ (V c).ker)
    (rest : (v.inertia : Set (Galois K)) ⊆ idle)
    {L : Matrix (n × m) Unit ℤ} {N : Matrix Unit (n × m) ℤ}
    (d : ℕ) (hs : Seed V U L N (fun g => χ (j g) ^ d)) :
    Good V U v r L N := by
  rcases r.eq_zero_or_pos with rfl | pos
  · exact ⟨(N * L) () (), by simp [dualMove, ← castInt_mul]⟩
  let F := v.arithFrob ^ r
  let A : Matrix (n × m) (n × m) ℤ := (s.J F).val ⊗ₖ 1
  have h : Seed s.B t.B L (N * A) (fun g => χ (j g) ^ d) := by
    filter_upwards [hs,s.near,t.near] with g e gs gt
    have bareEq : dualMove V U little g g = dualMove s.B t.B little g g := by
      unfold dualMove
      rw [s.core gs, t.core gt]
    rw [bareEq] at e
    have cm : A.castInt ℂ * dualMove s.B t.B little g g =
        dualMove s.B t.B little g g * A.castInt ℂ := by
      unfold A dualMove
      rw [castInt_kronecker, castInt_one, ← mul_kronecker_mul,
        ← mul_kronecker_mul, one_mul, mul_one, (s.commute ..).eq]
    refine ⟨e.1, ?_⟩
    rw [castInt_mul, Matrix.mul_assoc, cm, ← Matrix.mul_assoc, e.2, Matrix.smul_mul]
  refine Exists.imp ?_ (bare s.bare t.bare route ho v r pos ?_ d h)
  · intro z hz c ne
    have m : dualMove V U c F 1 = A.castInt ℂ * dualMove s.B t.B c F 1 := by
      unfold A
      rw [castInt_kronecker, castInt_one, move_left, move_left, ← mul_kronecker_mul,
        one_mul, s.factor]
    rw [← hz c ne, m, Matrix.mul_assoc, ← Matrix.mul_assoc, ← castInt_mul]
  · intro c ne g hg
    rw [MonoidHom.mem_ker, ← s.core (s.still g (rest hg))]
    exact unram c ne hg

/-! ## Clearing denominators -/

def col (x : n → ℂ) : Matrix n Unit ℂ := .of fun i _ => x i

omit [DecidableEq n] in
lemma clear (x : n → ℂ) (xq : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ (a : ℚ) (L : Matrix n Unit ℤ), (a : ℂ) ≠ 0 ∧ L.castInt ℂ = (a : ℂ) • col x := by
  choose q h using xq
  obtain ⟨a,l⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  change ∀ i, ∃ k : ℤ, (k : ℚ) = (a : ℤ) • q i at l
  choose k hk using l
  refine ⟨(a : ℤ), .of (fun i _ => k i),
    by exact_mod_cast (nonZeroDivisors.coe_ne_zero a), ?_⟩
  ext i j
  simpa [col,h,zsmul_eq_mul] using congrArg (fun r : ℚ => (r : ℂ)) (hk i)

omit [DecidableEq n] in
lemma eigen (x : n → ℂ) (a : ℚ) (L : Matrix n Unit ℤ)
    (h : L.castInt ℂ = (a : ℂ) • col x)
    (M : Matrix n n ℂ) (k : ℂ) (e : M *ᵥ x = k • x) :
    M * L.castInt ℂ = k • L.castInt ℂ := by
  rw [h, Matrix.mul_smul, smul_comm k]
  congr 1
  ext i j
  exact congrFun e i

end Century

open Century

public theorem Shell.pairing (s : Shell j idle V) (t : Shell j idle U)
    (route : Mark.Route j) (ho : IsOpenMap j)
    (v : FPlace K) (unram : ∀ c : View, c.ℓ ≠ v.p → v.inertia ≤ (V c).ker)
    (rest : (v.inertia : Set (Galois K)) ⊆ idle)
    (x y : n × m → ℂ) (xq : ∀ i, ∃ q : ℚ, x i = q) (yq : ∀ i, ∃ q : ℚ, y i = q) (d : ℕ)
    (eigenX : ∀ᶠ g in 𝓝 1, ((V little g).val ⊗ₖ (U little g).val) *ᵥ x =
      cyclo ℚ little.ℓ (j g) ^ d • x)
    (eigenY : ∀ᶠ g in 𝓝 1, ((V little g).val ⊗ₖ (U little g).val)ᵀ *ᵥ y =
      cyclo ℚ little.ℓ (j g) ^ d • y)
    (r : ℕ) :
    ∃ q : ℚ, ∀ c : View, c.ℓ ≠ v.p →
      y ⬝ᵥ (((V c (v.arithFrob ^ r)).val ⊗ₖ 1) *ᵥ x) = q := by
  obtain ⟨a,L,ha,hL⟩ := clear x xq
  obtain ⟨b,T,hb,hT⟩ := clear y yq
  have hs : Seed V U L Tᵀ (fun g => χ (j g) ^ d) := by
    filter_upwards [eigenX, eigenY] with g e f
    refine ⟨eigen x a L hL _ _ e, ?_⟩
    rw [castInt_transpose, ← transpose_transpose (dualMove V U little g g), ← transpose_mul,
      eigen y b T hT (dualMove V U little g g)ᵀ _ f, transpose_smul]
  obtain ⟨z,hz⟩ := shell s t route ho v r unram rest d hs
  refine ⟨z / (b * a), fun c ne => ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, eq_div_iff (mul_ne_zero hb ha), mul_comm,
    ← hz c ne, castInt_transpose, hL, hT, move_left, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
