module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
Right-factorization step in the Tile formula.

For each Hecke summand choose an integral β of det q trivial mod 2,
bringing k times the local rep into center times maximal compact. On
matrices, right multiplication by β bijects onto the locus where M k
kills the column-line of the local rep mod q. This reindexes Tile
contributions; notably for Iwahori summands, after normalizing the
center we have exact matching first column locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

variable {s : Spec} {q r : Nat.Primes} {A : Type*} [AddCommGroup A]
variable {X : Raw A} {k k' : Khat} {M N B : Mat} {x y : Vec}

abbrev Dir (q : Nat.Primes) := Option (ZMod q)

def dir : Dir q → Fin 2 → ZMod q
  | none => ![1,0]
  | some i => ![i,1]

def dirs (s : Spec) (q : Nat.Primes) : Finset (Dir q) :=
  if q ∈ s.U then Finset.univ.erase none else Finset.univ

def trim (k : Khat) (i : Dir q) (f : Mat → A) (M : Mat) : A :=
  if shadow q k M *ᵥ dir i = 0 then f M else 0

theorem trim_support (k : Khat) (i : Dir q) {f : Mat → A}
    (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport (trim k i f) := by
  apply hf.subset
  intro M h e
  exact h (by simp [trim,e])

theorem zero_mod_iff (q : Nat.Primes) (M : Mat) :
    castM (ZMod q) M = 0 ↔ ∃ N : Mat, M = (q.val:ℤ) • N := by
  constructor
  · intro h
    choose n hn using fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (show (M i j : ZMod q) = 0 from congrArg (fun m => m i j) h)
    exact ⟨of n, Matrix.ext hn⟩
  · rintro ⟨_,rfl⟩; rw [castM_scale]; simp

theorem wedge_zero {R : Type*} [Field R] {v : Fin 2 → R} (hv : v ≠ 0)
    {a b c d} (h : a*v 0+b*v 1=0) (g : c*v 0+d*v 1=0) :
    a*d - b*c = 0 := by
  by_contra t
  apply hv; ext i; fin_cases i
  · change v 0 = 0
    apply (mul_eq_zero.mp _).resolve_left t
    linear_combination d*h - b*g
  · change v 1 = 0
    apply (mul_eq_zero.mp _).resolve_left t
    linear_combination a*g - c*h

private theorem common_kernel {R : Type*} [Field R] {v : Fin 2 → R}
    {P Q : Sq R} (hv : v ≠ 0) (h : P *ᵥ v = 0) (g : Q *ᵥ v = 0) :
    P * Q.adjugate = 0 := by
  simp only [funext_iff,mulVec,dotProduct,Fin.sum_univ_two,Pi.zero_apply] at h g
  ext i j
  fin_cases j <;> simp [adjugate_fin_two, mul_apply, Fin.sum_univ_two]
  · linear_combination wedge_zero hv (h i) (g 1)
  · linear_combination -wedge_zero hv (h i) (g 0)

private def line (k : Khat) (i : Dir q) : Fin 2 → ZMod q :=
  (reduceK q (k q)).mat *ᵥ dir i

private theorem shadow_dir (k : Khat) (M) (i : Dir q) :
    shadow q k M *ᵥ dir i = castM _ M *ᵥ line k i := by
  rw [line,mulVec_mulVec]; rfl

private theorem line_ne (k : Khat) (i : Dir q) : line k i ≠ 0 := by
  intro h
  have t : dir i = 0 := by
    unfold line at h
    have g := congrArg (fun v => (reduceK q (k q))⁻¹ |>.mat |>.mulVec v) h
    rwa [mulVec_mulVec, ← GL2.mat_mul, inv_mul_cancel, GL2.mat_one, one_mulVec,
      mulVec_zero] at g
  cases i with
  | none => exact one_ne_zero (α:=ZMod q) (congrFun t 0)
  | some i => exact one_ne_zero (α:=ZMod q) (congrFun t 1)

theorem qscale_injective (q : Nat.Primes) :
    Function.Injective (fun M : Mat => (q.val:ℤ) • M) := by
  intro M N h
  ext i j
  exact mul_left_cancel₀ (show (q.val:ℤ) ≠ 0 by exact_mod_cast q.property.ne_zero)
    (congrArg (fun m : Mat => m i j) h)

private theorem factors {i : Dir q} (hd : B.det = q.val)
    (h : shadow q k B *ᵥ dir i = 0) (g : shadow q k M *ᵥ dir i = 0) :
    ∃ N, N*B=M := by
  rw [shadow_dir] at h g
  have ker : castM (ZMod q) (M*B.adjugate) = 0 := by
    rw [map_mul, castM, RingHom.map_adjugate]
    exact common_kernel (line_ne k i) g h
  obtain ⟨N,e⟩ := (zero_mod_iff ..).mp ker
  refine ⟨N,qscale_injective q ?_⟩
  dsimp
  rw [← smul_mul_assoc, ← e,mul_assoc,adjugate_mul,hd, Matrix.mul_smul,mul_one]

private theorem choose_step (hq : q ∉ s.S) (v : Fin 2 → ZMod q) :
    ∃ B : Mat, B.det = q.val ∧ EvenStep B ∧ castM _ B *ᵥ v = 0 := by
  have odd := odd_prime hq
  have odd' : (q.val : ZMod 2) = 1 := by
    obtain ⟨t,ht⟩ := odd
    simp [ht, show (2 : ZMod 2) = 0 by decide]
  by_cases h : v 1 = 0
  · refine ⟨!![q.val,0;0,1], by simp, ?_, ?_⟩
    · unfold EvenStep; ext i j; fin_cases i <;> fin_cases j <;> simp [odd']
    · ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,h]
  · let t := (v 0 / v 1).val
    refine ⟨!![1,(q.val-1:ℤ)*t;0,q.val], by simp, ?_, ?_⟩
    · unfold EvenStep; ext i j; fin_cases i <;> fin_cases j <;> simp [odd']
    · ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,t,h]

private def U : Dir q → Sq ℤ_[q]
  | none => !![1,0;0,q.val]
  | some i => !![q.val,i.val;0,1]

private theorem det_U (i : Dir q) : (U i).det = q.val := by cases i <;> simp [U]

private theorem inc_apply (H : Sq ℤ_[q]) (a b) : inc q H a b = (H a b : ℚ_[q]) := rfl
private theorem red_apply (H : Sq ℤ_[q]) (a b) : red q H a b = PadicInt.toZMod (H a b) := rfl

private theorem inc_U (i : Dir q) : inc q (U i) = (neighborLocal q i).mat := by
  ext a b; rw [inc_apply]
  cases i <;> fin_cases a <;> fin_cases b <;> simp [U, GL2.mul_apply,-ZMod.natCast_val]

private theorem kernel_U {i : Dir q} {H : Sq (ZMod q)}
    (h : H *ᵥ dir i = 0) : H * red q (U i) = 0 := by
  ext a b
  have t := congrFun h a
  cases i <;> fin_cases b <;>
    simp [mul_apply, Fin.sum_univ_two, red_apply, U, mulVec, dotProduct, dir] at t ⊢ <;> exact t

private theorem divided {H : Sq ℤ_[q]} (h : red q H = 0) :
    ∃ D : Sq ℤ_[q], H = (q.val:ℤ_[q]) • D := by
  choose d hd using fun a b => (mod_eq_zero (H a b)).mp (congrArg (fun m => m a b) h)
  exact ⟨of d, Matrix.ext hd⟩

private theorem local_q {i : Dir q} (hd : B.det = q.val)
    (h : shadow q k B *ᵥ dir i = 0) :
    ∃ u : GL2 ℤ_[q], frame q k B * U i = (q.val:ℤ_[q]) • u.mat := by
  obtain ⟨D,e⟩ := divided (H:=frame q k B * U i) (by
    rw [map_mul,red_frame]; exact kernel_U h)
  have t := congrArg Matrix.det e
  rw [det_mul,frame,det_mul,det_castM,hd,det_U,det_smul,Fintype.card_fin,
    Int.cast_natCast, GL2.det_mat] at t
  have : ((k q).det : ℤ_[q]) = D.det := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show (q.val:ℤ_[q]) ≠ 0 by exact_mod_cast q.property.ne_zero))
    rw [← t]; ring
  exact ⟨GL2.mk D (this ▸ (k q).det.isUnit), e⟩


private theorem col_U {i : Dir q} (hi : i ≠ none)
    {H D : Sq ℤ_[q]} (e : H * U i = (q.val:ℤ_[q]) • D) : col H = col D := by
  funext a
  apply mul_left_cancel₀ (show (q.val:ℤ_[q]) ≠ 0 by exact_mod_cast q.property.ne_zero)
  rw [mul_comm _ (col H a)]
  cases i with
  | none => contradiction
  | some i => simpa [col,mul_apply,Fin.sum_univ_two,U] using congrArg (fun m => m a 0) e

private def center (q : Nat.Primes) : Auto.G :=
  here q (GL2.scalar (uniformizer q))

private theorem normalize {i : Dir q} (hd : 0 < B.det)
    (he : frame q k B * U i = (q.val:ℤ_[q]) • (k' q).mat)
    (away : ∀ r, r ≠ q → frame r k B = (k' r).mat) :
    ratG (rat B hd) * (includeG k * neighbor q i) = includeG k' * center q := by
  rw [← mul_assoc]
  refine Auto.G.ext fun r => ?_
  rw [Auto.G.mul_apply, Auto.G.mul_apply (includeG k'), includeG_apply k', center]
  by_cases h : r = q
  · subst r
    rw [neighbor_self, here_self]
    apply GL2.mat_injective
    rw [GL2.mat_mul, GL2.mat_mul, target_rat, ← inc_frame, ← inc_U, ← map_mul,
      he, mat_scalar, Matrix.mul_smul, mul_one, ← inc_gl]
    ext a b; simp [inc_apply]
  · rw [neighbor_ne _ h, here_ne _ h, mul_one, mul_one]
    exact GL2.mat_injective (by rw [target_rat, ← inc_frame, away r h]; rfl)


def Record (s : Spec) (X : Raw A) (n : ℕ) (Y : Raw A) : Prop :=
  ∀ x y : Vec, Mixed x → Mixed y → ∀ k, P s X n x y k = eval Y x y k

variable {Y : Raw A} {n : ℕ}

private theorem shift_sum (hq : q ∉ s.S)
    (hY : Central Y) (hR : Record s X n Y) (hx : Mixed x) (hy : Mixed y)
    (k : Khat) (i : Dir q) (hi : i ∈ dirs s q) :
    eval (neighbor q i • Y) x y k =
      ∑ᶠ M, trim k i (dot (paint s X k) x y (2*((q.val*n:ℕ):ℤ))) M := by
  obtain ⟨B,hd,hb,h⟩ := choose_step hq (line k i)
  rw [← shadow_dir] at h
  obtain ⟨u,e⟩ := local_q hd h
  let k' : Khat := fun r => if t : q = r then t ▸ u else
    GL2.mk (frame r k B) (isUnit_frame k (by rw [hd,Int.cast_natCast]; exact unit_prime t))
  have away (r) (t : r ≠ q) : frame r k B = (k' r).mat := by simp [k',Ne.symm t]
  have ku : k' q = u := by simp [k']
  rw [← ku] at e
  have hs (r) (t : r ∈ s.S) := away r (by rintro rfl; contradiction)
  have hu (r) (t : r ∈ s.U) : col (frame r k B) = col (k' r).mat := by
    by_cases g : r = q
    · subst r
      exact col_U (by simpa [dirs,t] using hi) e
    · rw [away r g]

  have hp : 0 < B.det := by rw [hd]; exact_mod_cast q.property.pos
  rw [eval, Raw.translate_apply, ← Y.covariant (rat B hp), normalize hp e away,
    ← point_mul hp hx, ← point_mul hp hy, shift (hY (center q) (here_scalar_mem_center _)),
    ← eval, ← hR _ _ (hx.mul hb) (hy.mul hb) k']
  refine reindex _ (mul_right_inj hp.ne') ?_ ?_
  · intro M hM
    refine factors hd h ?_
    by_contra t
    exact hM (by rw [trim,_root_.ite_eq_right t])
  · intro M
    rw [dot_move hb hp.ne' hs hu, trim, shadow_mul, ← mulVec_mulVec, h, mulVec_zero,
      _root_.ite_eq_left rfl, hd, Nat.cast_mul, mul_assoc, mul_comm (n:ℤ)]

private theorem operator_sum (s : Spec) (q) (Y : Raw A) :
    operator s q Y = ∑ i ∈ dirs s q, neighbor q i • Y := by
  rw [operator,dirs]
  split
  · rw [up_eq_sum]
    exact Finset.sum_bij (fun i _ => some i) (by simp) (by simp)
      (by rintro (_|i) <;> simp) (by simp)
  · exact hecke_eq_sum ..

theorem move (hq : q ∉ s.S)
    (hY : Central Y) (hR : Record s X n Y) (hx : Mixed x) (hy : Mixed y)
    (k : Khat) :
    eval (operator s q Y) x y k =
      ∑ᶠ M, ∑ i ∈ dirs s q, trim k i (dot (paint s X k) x y (2*((q.val*n:ℕ):ℤ))) M := by
  rw [eval,operator_sum,Raw.sum_apply]
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl (shift_sum hq hY hR hx hy k)
  · exact fun _ _ => trim_support _ _ (dot_support _ hx hy _)

private theorem operator_local (s : Spec) (q) :
    LocalOp q (operator s q : AddMonoid.End (Raw A)) := by
  rw [operator]; split
  · exact localOp_up _
  · exact localOp_hecke _

theorem operator_central (s : Spec) (q) (h : Central X) :
    Central (operator s q X) :=
  (operator_local s q).central h

theorem operator_commute (s : Spec) (q r) :
    Commute (operator s q : AddMonoid.End (Raw A)) (operator s r) := by
  rcases eq_or_ne q r with rfl|h
  · exact .refl _
  exact (operator_local s q).commute_ne (operator_local s r) h

theorem Tuned.operator' (q) (h : Tuned s X) : Tuned s (operator s q X) := by
  refine ⟨operator_central _ _ h.central, fun r t => ?_, fun r t u => ?_⟩
  · rcases eq_or_ne r q with rfl|g
    · rw [operator,_root_.ite_eq_left t]
      exact (h.designated _ t).up
    · exact (operator_local s q).fixedAt_ne g (h.designated _ t)
  · rcases eq_or_ne r q with rfl|g
    · rw [operator,_root_.ite_eq_right u]
      exact (h.spherical _ t u).hecke
    · exact (operator_local s q).fixedAt_ne g (h.spherical _ t u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
