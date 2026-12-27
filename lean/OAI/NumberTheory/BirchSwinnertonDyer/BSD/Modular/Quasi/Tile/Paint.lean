module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
Basic principles for painting via candidates. Independence, deletion,
and matrix-change lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

variable {s : Spec} {q r : Nat.Primes} {A : Type*} [AddCommGroup A]
variable {X : Raw A} {k k' : Khat} {M N B : Mat} {x y : Vec}

section Matrix
variable {R T : Type*} [CommRing R] [CommRing T]

@[simp] theorem castM_apply (M : Mat) (i j) : castM R M i j = (M i j : R) := rfl

@[simp] theorem det_castM (M : Mat) : (castM R M).det = M.det :=
  ((Int.castRingHom R).map_det _).symm

theorem castM_scale (n : ℤ) (M : Mat) : castM R (n • M) = (n:R) • castM R M := by rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem map_castM (f : R →+* T) (M : Mat) : f.mapMatrix (castM R M) = castM T M := by
  ext; simp

theorem col_mul (P Q : Sq R) : col (P*Q) = P *ᵥ col Q := rfl

end Matrix

def inc (q : Nat.Primes) : Sq ℤ_[q] →+* Sq ℚ_[q] :=
  PadicInt.Coe.ringHom.mapMatrix
def red (q : Nat.Primes) : Sq ℤ_[q] →+* Sq (ZMod q) :=
  PadicInt.toZMod.mapMatrix

theorem inc_inj : Function.Injective (inc q) := by
  intro _ _ h; ext i j
  exact PadicInt.ext (congrArg (fun m => m i j) h)

theorem inc_gl (u : GL2 ℤ_[q]) : inc q u.mat = (includeK q u).mat := rfl
theorem red_gl (u : GL2 ℤ_[q]) : red q u.mat = (reduceK q u).mat := rfl

theorem inc_cast (M : Mat) : inc q (castM _ M) = castM _ M := map_castM ..
theorem red_cast (M : Mat) : red q (castM _ M) = castM _ M := map_castM ..

def frame (q : Nat.Primes) (k : Khat) (M : Mat) : Sq ℤ_[q] :=
  castM _ M * (k q).mat

theorem inc_frame (k : Khat) (M) : inc q (frame q k M) = target q k M := by
  rw [frame,map_mul,inc_cast,inc_gl]; rfl
theorem red_frame (k : Khat) (M) : red q (frame q k M) = shadow q k M := by
  rw [frame,map_mul,red_cast,red_gl]; rfl

theorem inc_det (H : Sq ℤ_[q]) : (inc q H).det = (H.det : ℚ_[q]) :=
  (PadicInt.Coe.ringHom.map_det _).symm


theorem det_unit (u : GL2 ℤ_[q]) : ‖(includeK q u).mat.det‖ = 1 := by
  rw [← inc_gl,inc_det,GL2.det_mat]
  exact PadicInt.isUnit_iff.mp u.det.isUnit

theorem target_det (k : Khat) (M) : ‖(target q k M).det‖ = ‖(M.det : ℚ_[q])‖ := by
  rw [target,det_mul,norm_mul,det_castM,det_unit,mul_one]

theorem unit_prime {q r : Nat.Primes} (h : q ≠ r) : IsUnit (q.val : ℤ_[r]) := by
  apply (mod_nonzero_iff_unit _).mp
  rw [map_natCast]
  intro t
  have d := (ZMod.natCast_eq_zero_iff ..).mp t
  exact h (Subtype.ext (((Nat.prime_dvd_prime_iff_eq r.property q.property).mp d).symm))

theorem norm_prime {q r : Nat.Primes} (h : q ≠ r) : ‖(q.val : ℚ_[r])‖ = 1 := by
  have : ‖((q.val : ℤ_[r]) : ℚ_[r])‖ = 1 := PadicInt.isUnit_iff.mp (unit_prime h)
  simpa

theorem Candidate.size {g} (hg : Candidate s k M g) (h : q ∈ s.S) :
    ‖(2:ℚ_[q])‖ ≤ ‖(M.det : ℚ_[q])‖ := by
  rw [← target_det k, ← hg.exactAt q h, GL2.det_mat]
  exact hg.bound q h

theorem delete (X : Raw A) (k : Khat) (h : q ∈ s.S) (n : ℕ) (x y : Vec) :
    P s X (q.val*n) x y k = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro M
  rw [dot,label]
  split
  · rename_i he
    suffices paint s X k M = 0 by rw [this,smul_zero]
    by_contra t
    obtain ⟨_,hg⟩ := paint_ne _ _ t
    have ge := hg.size h
    rw [he.2] at ge
    push_cast at ge
    rw [norm_mul, norm_mul] at ge
    have hn : ‖(n:ℚ_[q])‖ ≤ 1 := by simpa using (n:ℤ_[q]).property
    exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr (by norm_num)) ((mul_le_of_le_one_right
      (norm_nonneg _) hn).trans_lt Padic.norm_p_lt_one)).not_ge ge
  · exact zero_smul ..

open Filter

theorem local_global (X : Raw A) {g : Auto.G}
    (h : ∀ q, here q (g q) • X = X) :
    g • X = X := by
  obtain ⟨K,hK⟩ := X.smooth
  let S := {q | g q ∉ (K q).image}
  have hs : S.Finite := by
    have : ∀ᶠ q in cofinite, g q ∈ (K q).image := by
      filter_upwards [g.integral,K.full] with q hg he
      rwa [he, LocalLevel.image_top]
    exact this
  have : Auto.G.cut Sᶜ g ∈ K.sub := by
    refine Level.mem_sub.mpr fun q => ?_
    by_cases hq : q ∈ Sᶜ
    · rw [Auto.G.cut_mem _ hq]
      exact not_not.mp hq
    · rw [Auto.G.cut_notMem _ hq]; exact Subgroup.one_mem _
  rw [← Auto.G.cut_mul_cut_compl S g, mul_smul, hK _ this]
  refine Auto.G.cut_induction (P:=fun g => g • X = X) (one_smul ..)
    (fun a b => by rw [mul_smul,b,a]) hs (fun q _ => h q)

private theorem iw_of_col (u v : GL2 ℤ_[q])
    (e : col (reduceK q u).mat = col (reduceK q v).mat) :
    u⁻¹*v ∈ (iw q).sub := by
  have : col (reduceK q (u⁻¹*v)).mat = col (1:Sq (ZMod q)) := by
    rw [map_mul, GL2.mat_mul, col_mul, ← e, ← col_mul, ← GL2.mat_mul, ← map_mul,
      inv_mul_cancel, map_one]
    rfl
  rw [mem_iw]
  exact congrFun this 1


variable {g : Auto.G}

theorem shift {t : Auto.G} (h : t • X = X) (g : Auto.G) (a b) :
    X (g*t) a b = X g a b := congrArg (fun Y : Raw A => Y g a b) h

theorem Candidate.paint_eq (HG : Candidate s k M g) (hx : Tuned s X) :
    paint s X k M = X g (1:ℚ) (-1:ℚ) := by
  have he : ∃ g, Candidate s k M g := ⟨_,HG⟩
  rw [paint,_root_.dite_eq_left he]
  suffices (g⁻¹*he.choose) • X = X by simpa using shift this g (1:ℚ) (-1:ℚ)
  have HH := he.choose_spec
  apply local_global
  intro q
  rw [Auto.G.mul_apply, Auto.G.inv_apply]
  by_cases h : q ∈ s.S
  · have : g q = he.choose q :=
      GL2.mat_injective ((HG.exactAt q h).trans (HH.exactAt q h).symm)
    simp [this]
  by_cases h' : q ∈ s.U
  · obtain ⟨u,hu,eu⟩ := HG.column q h'
    obtain ⟨v,hv,ev⟩ := HH.column q h'
    rw [← hu, ← hv, ← map_inv, ← map_mul]
    exact hx.designated q h' _ (iw_of_col u v (eu.trans ev.symm))
  · apply (hx.spherical q h h').image
    rw [LocalLevel.image_top]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (HG.other q h h')) (HH.other q h h')


theorem paint_match (s : Spec) (X : Raw A)
    (hs : ∀ q ∈ s.S, target q k M = target q k' N)
    (hu : ∀ q ∈ s.U, col (shadow q k M) = col (shadow q k' N)) :
    paint s X k M = paint s X k' N := by
  have e : Candidate s k M = Candidate s k' N := by
    funext g
    apply propext
    constructor
    · intro h
      exact ⟨h.bound, fun q t => by rw [← hs q t, h.exactAt q t],
        fun q t => by rw [← hu q t]; exact h.column q t, h.other⟩
    · intro h
      exact ⟨h.bound, fun q t => by rw [hs q t, h.exactAt q t],
        fun q t => by rw [hu q t]; exact h.column q t, h.other⟩
  unfold paint
  rw [e]

theorem target_mul (q) (k : Khat) (M B : Mat) :
    target q k (M*B) = castM _ M * target q k B := by simp [target,mul_assoc]

theorem shadow_mul (q) (k : Khat) (M B : Mat) :
    shadow q k (M*B) = castM _ M * shadow q k B := by simp [shadow,mul_assoc]

theorem paint_move (X : Raw A) (M : Mat)
    (hs : ∀ q ∈ s.S, frame q k B = (k' q).mat)
    (hu : ∀ q ∈ s.U, col (frame q k B) = col (k' q).mat) :
    paint s X k' M = paint s X k (M*B) := by
  apply paint_match
  · intro q h
    rw [target_mul, ← inc_frame k, hs q h]
    rfl
  · intro q h
    rw [shadow_mul, ← red_frame k, shadow, col_mul,col_mul]
    congr 1
    exact funext fun i => congrArg PadicInt.toZMod (congrFun (hu q h).symm i)

theorem mat_scalar {R : Type*} [CommRing R] (a : Rˣ) :
    (GL2.scalar a).mat = (a:R) • (1:Sq R) := by
  ext i j
  simp [GL2.scalar_apply, Matrix.one_apply]

private theorem scalar_frame (q) (k : Khat) (M) (z : Uhat) :
    frame q (Khat.scalar z * k) M = (Khat.scalar z q).mat * frame q k M := by
  simp [frame, GL2.mat_mul, mat_scalar]

private theorem scalar_candidate (z : Uhat) (h : Candidate s k M g) :
    Candidate s (Khat.scalar z * k) M (includeG (Khat.scalar z) * g) := by
  constructor
  · intro q t
    rw [Auto.G.mul_apply, includeG_apply, ← GL2.det_mat, GL2.mat_mul, det_mul,
      norm_mul, det_unit, one_mul, GL2.det_mat]
    exact h.bound q t
  · intro q t
    rw [← inc_frame, scalar_frame, map_mul, inc_gl, inc_frame,
        Auto.G.mul_apply, includeG_apply, GL2.mat_mul, h.exactAt q t]
  · intro q t
    obtain ⟨u,hu,e⟩ := h.column q t
    refine ⟨Khat.scalar z q * u, by rw [map_mul, hu]; rfl, ?_⟩
    rw [map_mul, GL2.mat_mul, ← red_frame, scalar_frame, map_mul, red_gl, red_frame,
      col_mul, col_mul, e]
  · exact fun q h₁ h₂ => Subgroup.mul_mem _ ⟨_,rfl⟩ (h.other q h₁ h₂)


private theorem scalar_paint (z : Uhat) (hx : Tuned s X) (k : Khat) (M) :
    paint s X (Khat.scalar z * k) M = paint s X k M := by
  by_cases h : ∃ g, Candidate s k M g
  · obtain ⟨g,hg⟩ := h
    have hc := include_scalar_mem_center z
    rw [(scalar_candidate z hg).paint_eq hx, hg.paint_eq hx, ← Subgroup.mem_center_iff.mp hc g]
    exact shift (hx.central _ hc) ..
  · have h' : ¬ ∃ g, Candidate s (Khat.scalar z * k) M g := by
      rintro ⟨_,hg⟩
      have t := scalar_candidate z⁻¹ hg
      rw [map_inv, inv_mul_cancel_left] at t
      exact h ⟨_,t⟩
    simp [paint,h,h']

theorem paint_scale (hx : Tuned s X) (hq : q ∉ s.S) (hq' : q ∉ s.U) (k : Khat) (M) :
    paint s X k ((q.val:ℤ) • M) = paint s X k M := by
  let z : Uhat := fun r => if h : q ≠ r then (unit_prime h).unit else 1
  let B : Mat := (q.val:ℤ) • (1:Mat)
  have e (r : Nat.Primes) (h : q ≠ r) :
      frame r k B = ((Khat.scalar z * k) r).mat := by
    rw [Pi.mul_apply, Khat.scalar_apply, GL2.mat_mul, mat_scalar, frame, castM_scale, map_one]
    simp [z,h]
  have e₁ (r) (h : r ∈ s.S) := e r (by rintro rfl; contradiction)
  have e₂ (r) (h : r ∈ s.U) := congrArg col (e r (by rintro rfl; contradiction))
  simpa only [B, Matrix.mul_smul, mul_one, scalar_paint z hx] using (paint_move X M e₁ e₂).symm

theorem column_ne (X : Raw A) (h : q ∈ s.U) (t : paint s X k M ≠ 0) :
    col (shadow q k M) ≠ 0 := by
  obtain ⟨_,hg⟩ := paint_ne _ _ t
  obtain ⟨u,-,e⟩ := hg.column q h
  intro he
  let v := reduceK q u
  have : col (1:Sq (ZMod q)) = 0 := by
    change col (1:GL2 (ZMod q)).mat = 0
    rw [← inv_mul_cancel v, GL2.mat_mul, col_mul, e, he, mulVec_zero]
  exact one_ne_zero (α:=ZMod q) (congrFun this 0)

/-! Rational positive transforms. -/

def rat (B : Mat) (h : 0 < B.det) : GQ :=
  GQ.mk (castM _ B) (by simpa)

theorem point_mul (h : 0 < B.det) (hx : Mixed x) :
    point (B *ᵥ x) = rat B h • point x := by
  have ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    have := odd_ne hx
    omega
  rw [point,point,GQ.smul_cuspOf _ (by exact_mod_cast ne)]
  simp [rat,mulVec,dotProduct,Fin.sum_univ_two]

theorem target_rat (k : Khat) (h : 0 < B.det) :
    ((ratG (rat B h) * includeG k) q).mat = target q k B := by
  rw [Auto.G.mul_apply,includeG_apply,ratG_apply,GL2.mat_mul,target]
  rfl

theorem isUnit_frame (k : Khat) (h : IsUnit (B.det : ℤ_[q])) :
    IsUnit (frame q k B).det := by
  rw [frame,det_mul,det_castM,GL2.det_mat]
  exact h.mul (k q).det.isUnit

theorem turn_candidate (k : Khat) (he : M.det = 2) :
    Candidate s k M (ratG (rat M (by omega)) * includeG k) := by
  have hp : 0 < M.det := by omega
  have claim (q) (hq : q ∉ s.S) : ∃ u : GL2 ℤ_[q],
      includeK q u = (ratG (rat M hp) * includeG k) q ∧
      col (reduceK q u).mat = col (shadow q k M) := by
    have t : IsUnit (M.det : ℤ_[q]) := by
      rw [he]
      simpa [dyad] using unit_prime (q:=dyad) (r:=q) (by rintro rfl; exact hq s.two)
    refine ⟨GL2.mk _ (isUnit_frame k t), GL2.mat_injective ?_, ?_⟩
    · rw [target_rat]
      exact inc_frame ..
    · rw [← red_frame]
      rfl
  refine ⟨?_, fun _ _ => target_rat .., fun q h => claim q (not_S h), fun q h _ => ?_⟩
  · intro q _
    rw [← GL2.det_mat,target_rat,target_det,he]; simp
  obtain ⟨_,e,_⟩ := claim q h
  exact ⟨_,e⟩

def EvenStep (B : Mat) := castM (ZMod 2) B = 1

private theorem odd_test (z : ℤ) : Odd z ↔ (z : ZMod 2) ≠ 0 := by
  simp [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd]

theorem Mixed.mul (hx : Mixed x) (h : EvenStep B) : Mixed (B *ᵥ x) := by
  have e : (fun i => ((B *ᵥ x) i : ZMod 2)) = fun i => (x i : ZMod 2) := by
    have : (fun i => ((B *ᵥ x) i : ZMod 2)) = castM (ZMod 2) B *ᵥ fun i => (x i : ZMod 2) := by
      funext i; simp [mulVec,dotProduct]
    rw [this,h,one_mulVec]
  rw [Mixed, odd_test, Int.cast_add]
  simpa only [Mixed, odd_test, Int.cast_add, congrFun e] using hx

theorem solid_mul (M : Mat) (h : EvenStep B) : Solid (M*B) ↔ Solid M := by
  unfold EvenStep at h
  simp only [Solid,odd_test,← castM_apply,map_mul,h,mul_one]


/-- Reindexing law for each matrix contributing to the Tile sum. -/
theorem dot_move (hB : EvenStep B) (hp : B.det ≠ 0)
    (hs : ∀ q ∈ s.S, frame q k B = (k' q).mat)
    (hu : ∀ q ∈ s.U, col (frame q k B) = col (k' q).mat)
    (X : Raw A) (x y) (d) (M) :
    dot (paint s X k') (B *ᵥ x) (B *ᵥ y) d M =
      dot (paint s X k) x y (d*B.det) (M*B) := by
  rw [dot,dot,paint_move X M hs hu,label,label]
  simp only [solid_mul _ hB,det_mul,mul_left_inj' hp,mul_assoc,mul_edge]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
