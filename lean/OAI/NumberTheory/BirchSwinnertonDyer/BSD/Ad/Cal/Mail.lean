module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Coord
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Dyadic labels on a uniform band

Arithmetic label type, matrix transport and compatibility with real-band labels. The
primary matrix in the API acts on wires; `send` is pullback on labels (two copies), `stamp`
is the label forward map for an invertible wire matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open Matrix

/-- Arithmetic labels of depth `b` for complex wires indexed by `ι`. Definitionally uniform
band labels (at depth the band width). -/
abbrev Mail (b : ℕ) (ι : Type) := ι × Fin 2 → ZMod (2^b)

variable {ι κ ν : Type}

section
variable [Fintype ι]

/-- Pullback on dyadic labels, separately on each copy. -/
def send (b : ℕ) (f : Matrix ι κ ℤ_[2]) : Mail b ι →+ Mail b κ where
  toFun x := fun j ↦ ∑ i, PadicInt.toZModPow b (f i j.1) * x (i,j.2)
  map_zero' := by funext; simp
  map_add' x y := by funext; simp [mul_add, Finset.sum_add_distrib]

lemma send_apply (b : ℕ) (f : Matrix ι κ ℤ_[2]) (x : Mail b ι) (j : κ × Fin 2) :
    send b f x j = ∑ i, PadicInt.toZModPow b (f i j.1) * x (i,j.2) := rfl

lemma send_mulVec (b : ℕ) (f : Matrix ι κ ℤ_[2]) (x : Mail b ι) (c : Fin 2) :
    (fun j ↦ send b f x (j,c)) =
      (f.map (PadicInt.toZModPow b))ᵀ *ᵥ fun i ↦ x (i,c) := rfl

lemma send_add (b : ℕ) (f g : Matrix ι κ ℤ_[2]) :
    send b (f+g) = send b f + send b g := by
  ext x j
  simp [send_apply, add_mul, Finset.sum_add_distrib]

lemma send_neg (b : ℕ) (f : Matrix ι κ ℤ_[2]) :
    send b (-f) = -send b f := by
  ext x j
  simp [send_apply]

@[simp] lemma send_zero (b : ℕ) : send b (0 : Matrix ι κ ℤ_[2]) = 0 := by
  ext x j
  simp [send_apply]

lemma send_mul [Fintype κ] (b : ℕ) (f : Matrix ι κ ℤ_[2]) (g : Matrix κ ν ℤ_[2]) :
    send b (f*g) = (send b g).comp (send b f) := by
  ext x ⟨j,c⟩
  have h := send_mulVec b (f*g) x c
  rw [Matrix.map_mul, transpose_mul, ← mulVec_mulVec, ← send_mulVec, ← send_mulVec] at h
  exact congrFun h j

lemma send_congr (b : ℕ) {f g : Matrix ι κ ℤ_[2]}
    (h : f.map (PadicInt.toZModPow b) = g.map (PadicInt.toZModPow b)) :
    send b f = send b g := by
  ext x ⟨j,c⟩
  have e := send_mulVec b f x c
  rw [h, ← send_mulVec] at e
  exact congrFun e j

variable [DecidableEq ι]

@[simp] lemma send_one (b : ℕ) :
    send b (1 : Matrix ι ι ℤ_[2]) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext; intro x; funext ⟨j,c⟩
  simp [send_apply, Matrix.one_apply, apply_ite]

lemma send_left (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) :
    Function.LeftInverse (send b f⁻¹) (send b f) := by
  intro x
  rw [← AddMonoidHom.comp_apply, ← send_mul, mul_nonsing_inv _ ((f.isUnit_iff_isUnit_det).mp h),
    send_one, AddMonoidHom.id_apply]

lemma send_right (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) :
    Function.RightInverse (send b f⁻¹) (send b f) := by
  intro x
  rw [← AddMonoidHom.comp_apply, ← send_mul, nonsing_inv_mul _ ((f.isUnit_iff_isUnit_det).mp h),
    send_one, AddMonoidHom.id_apply]

/-- Pullback as additive equivalence. -/
def sendAddEquiv (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) :
    Mail b ι ≃+ Mail b ι where
  toFun := send b f
  invFun := send b f⁻¹
  left_inv := send_left b f h
  right_inv := send_right b f h
  map_add' := map_add _

/-- Label forward equivalence. -/
def stamp (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) :
    Mail b ι ≃+ Mail b ι :=
  (sendAddEquiv b f h).symm

lemma stamp_apply (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) (x) :
    stamp b f h x = send b f⁻¹ x := rfl

lemma stamp_symm_apply (b : ℕ) (f : Matrix ι ι ℤ_[2]) (h : IsUnit f) (x) :
    (stamp b f h).symm x = send b f x := rfl

@[simp] lemma stamp_one (b : ℕ) :
    stamp b (1 : Matrix ι ι ℤ_[2]) isUnit_one = AddEquiv.refl _ := by
  ext x : 1
  simp [stamp_apply]

lemma stamp_mul (b : ℕ) (f g : Matrix ι ι ℤ_[2]) (hf : IsUnit f) (hg : IsUnit g) :
    stamp b (f*g) (hf.mul hg) = (stamp b g hg).trans (stamp b f hf) := by
  ext x : 1
  simp [stamp_apply, Matrix.mul_inv_rev, send_mul]

lemma stamp_congr (b : ℕ) {f g : Matrix ι ι ℤ_[2]} {hf : IsUnit f} {hg : IsUnit g}
    (h : f.map (PadicInt.toZModPow b) = g.map (PadicInt.toZModPow b)) :
    stamp b f hf = stamp b g hg := by
  unfold stamp
  congr 1
  ext x : 1
  exact DFunLike.congr_fun (send_congr b h) x

/-- Induced representation on labels. -/
def stampHom (b : ℕ) {G : Type*} [Group G] (f : G →* Matrix ι ι ℤ_[2]) :
    G →* Equiv.Perm (Mail b ι) where
  toFun x := (stamp b (f x) ((Group.isUnit _).map f)).toEquiv
  map_one' := by simp; rfl
  map_mul' x y := by
    simp only [map_mul, stamp_mul b _ _ ((Group.isUnit x).map f) ((Group.isUnit y).map f)]
    rfl

end

/-! ## Integral compatibility -/

private def both (f : Matrix ι κ ℤ) : Matrix (κ × Fin 2) (ι × Fin 2) ℤ :=
  .of fun j i ↦ if i.2 = j.2 then f i.1 j.1 else 0

private lemma rMat_both (f : Matrix ι κ ℤ) :
    rMat (f.map (Int.castRingHom ℂ))ᵀ = (both f).map (Int.castRingHom ℝ) := by
  ext ⟨j,c⟩ ⟨i,d⟩
  simp only [rMat_apply, transpose_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [← Complex.ofReal_intCast, rMul_ofReal]
  simp [both, one_apply, eq_comm (a:=d), apply_ite Int.cast]

lemma send_pass (f : Matrix ι κ ℤ) (B : Band) :
    PassBands (rMat (f.map (Int.castRingHom ℂ))ᵀ) (fun _ ↦ B) (fun _ ↦ B) := by
  rw [rMat_both]
  exact PassBands.integral _ _

lemma send_map [Fintype ι] (f : Matrix ι κ ℤ) (B : Band) :
    (send_pass f B).map = send B.width (f.map (Int.castRingHom ℤ_[2])) := by
  apply AddMonoidHom.ext
  intro x
  rw [PassBands.map_apply, rMat_both, Labels.run_integral]
  funext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, both, send_apply]

section
variable [Fintype ι] [DecidableEq ι]

private lemma left_int (K : Type*) [CommRing K] (f : Matrix ι ι ℤ) (h : IsUnit f) :
    f⁻¹.map (Int.castRingHom K) * f.map (Int.castRingHom K) = 1 := by
  rw [← Matrix.map_mul, nonsing_inv_mul _ ((f.isUnit_iff_isUnit_det).mp h)]
  exact map_one (Int.castRingHom K).mapMatrix

lemma stamp_fits (f : Matrix ι ι ℤ) (h : IsUnit f) (B : Band) :
    FitsBands (labels (f.map (Int.castRingHom ℂ))) (fun _ ↦ B) (fun _ ↦ B) := by
  rw [labels, inv_eq_left_inv (left_int ℂ f h)]
  have hf := send_pass f⁻¹ B
  have hg := send_pass f B
  have e : rMat (f.map (Int.castRingHom ℂ))ᵀ * rMat (f⁻¹.map (Int.castRingHom ℂ))ᵀ = 1 := by
    rw [← rMat_mul, ← transpose_mul, left_int ℂ f h, transpose_one, rMat_one]
  exact ⟨.ofLeftInv hf.low hg.low e, .ofLeftInv hf.high hg.high e⟩

lemma stamp_map (f : Matrix ι ι ℤ) (h : IsUnit f) (B : Band) :
    (stamp_fits f h B).map = stamp B.width (f.map (Int.castRingHom ℤ_[2]))
      (h.map (Int.castRingHom ℤ_[2]).mapMatrix) := by
  ext x : 1
  rw [FitsBands.map_apply, labels, inv_eq_left_inv (left_int ℂ f h), stamp_apply,
    inv_eq_left_inv (left_int ℤ_[2] f h), ← send_map]
  rfl

end

/-! ## Single-wire endpoints -/

abbrev Twin (b : ℕ) := Fin 2 → ZMod (2^b)

/-- Send a twin via a row. -/
def sendWrite (b : ℕ) (v : ι → ℤ_[2]) : Twin b →+ Mail b ι where
  toFun x := fun j ↦ PadicInt.toZModPow b (v j.1) * x j.2
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add]

lemma sendWrite_apply (b : ℕ) (v : ι → ℤ_[2]) (x : Twin b) (j : ι × Fin 2) :
    sendWrite b v x j = PadicInt.toZModPow b (v j.1) * x j.2 := rfl

/-- Send to a twin via a column. -/
def sendRead [Fintype ι] (b : ℕ) (v : ι → ℤ_[2]) : Mail b ι →+ Twin b where
  toFun x := fun d ↦ ∑ i, PadicInt.toZModPow b (v i) * x (i,d)
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add, Finset.sum_add_distrib]

lemma sendRead_apply [Fintype ι] (b : ℕ) (v : ι → ℤ_[2]) (x : Mail b ι) (d : Fin 2) :
    sendRead b v x d = ∑ i, PadicInt.toZModPow b (v i) * x (i,d) := rfl

lemma sendWrite_vecMul [Fintype ι] (b : ℕ) (v : ι → ℤ_[2]) (f : Matrix ι κ ℤ_[2]) :
    sendWrite b (v ᵥ* f) = (send b f).comp (sendWrite b v) := by
  apply AddMonoidHom.ext
  intro x
  funext d
  simp only [sendWrite_apply, AddMonoidHom.comp_apply, send_apply, Matrix.vecMul, dotProduct,
    map_sum, _root_.map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros; ring

lemma sendRead_mulVec [Fintype ι] [Fintype κ] (b : ℕ) (f : Matrix ι κ ℤ_[2]) (v : κ → ℤ_[2]) :
    sendRead b (f *ᵥ v) = (sendRead b v).comp (send b f) := by
  apply AddMonoidHom.ext
  intro x
  funext d
  simp only [sendRead_apply, AddMonoidHom.comp_apply, send_apply, Matrix.mulVec, dotProduct,
    map_sum, _root_.map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intros
  apply Finset.sum_congr rfl
  intros; ring

lemma sendRead_sendWrite [Fintype ι] (b : ℕ) (v w : ι → ℤ_[2]) (x : Twin b) :
    sendRead b w (sendWrite b v x) = PadicInt.toZModPow b (v ⬝ᵥ w) • x := by
  funext d
  simp only [sendRead_apply, sendWrite_apply, Pi.smul_apply, smul_eq_mul, dotProduct, map_sum,
    _root_.map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros; ring

private lemma rMul_int (n : ℤ) (a b : Fin 2) :
    rMul (n : ℂ) a b = ((if a=b then n else 0 : ℤ) : ℝ) := by
  rw [← Complex.ofReal_intCast, rMul_ofReal]
  simp [one_apply, apply_ite Int.cast]

lemma sendWrite_pass (v : ι → ℤ) (B : Band) :
    PassBands (Matrix.of (fun (j : ι × Fin 2) i ↦ rMul (v j.1) j.2 i))
      (fun _ ↦ B) (fun _ ↦ B) := by
  convert PassBands.integral
    (Matrix.of fun (j : ι × Fin 2) i ↦ if j.2=i then v j.1 else 0) B using 1
  ext; apply rMul_int

lemma sendWrite_map (v : ι → ℤ) (B : Band) :
    (sendWrite_pass v B).map = sendWrite B.width (fun i ↦ v i) := by
  have e : Matrix.of (fun (j : ι × Fin 2) i ↦ rMul (v j.1) j.2 i) =
      (Matrix.of fun (j : ι × Fin 2) i ↦ if j.2=i then v j.1 else 0).map (Int.castRingHom ℝ) := by
    ext; apply rMul_int
  apply AddMonoidHom.ext
  intro x
  rw [PassBands.map_apply, e, Labels.run_integral]
  funext j
  simp [Matrix.mulVec, dotProduct, sendWrite_apply]

lemma sendRead_pass (v : ι → ℤ) (B : Band) :
    PassBands (Matrix.of (fun j (i : ι × Fin 2) ↦ rMul (v i.1) j i.2))
      (fun _ ↦ B) (fun _ ↦ B) := by
  convert PassBands.integral
    (Matrix.of fun j (i : ι × Fin 2) ↦ if j=i.2 then v i.1 else 0) B using 1
  ext; apply rMul_int

lemma sendRead_map [Fintype ι] (v : ι → ℤ) (B : Band) :
    (sendRead_pass v B).map = sendRead B.width (fun i ↦ v i) := by
  have e : Matrix.of (fun j (i : ι × Fin 2) ↦ rMul (v i.1) j i.2) =
      (Matrix.of fun j (i : ι × Fin 2) ↦ if j=i.2 then v i.1 else 0).map (Int.castRingHom ℝ) := by
    ext; apply rMul_int
  apply AddMonoidHom.ext
  intro x
  rw [PassBands.map_apply, e, Labels.run_integral]
  funext j
  simp [Matrix.mulVec, dotProduct, sendRead_apply, Fintype.sum_prod_type]

/-- Uniform band in the comparison theorem: `l` units left and `h` right, `m` digits per unit. -/
def band (l h m : ℕ) : Band where
  lo := -↑(l*m)
  hi := ↑(h*m)
  le := by omega

lemma band_lo (l h m : ℕ) : (band l h m).lo = -↑(l*m) := rfl
lemma band_hi (l h m : ℕ) : (band l h m).hi = ↑(h*m) := rfl

lemma band_width (l h m : ℕ) : (band l h m).width = (l+h)*m := by
  rw [add_mul, Band.width, band_hi, band_lo]
  omega

lemma band_same (l m : ℕ) : band l l m = Band.symm (l*m) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
