module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Poem

/-!
# Finite circular scores

Rational trial vectors and a small verification engine, for
certifying inequalities in the point-trap calculation of the
reflecting proof. We take advantage of the tridiagonal structure
and of reflection symmetry. No error analysis (even roundoff)
is needed for checking a single trial on its own.

We divide the coefficient at occupations p,q by √(p! q!).
Then vertical position, vertical derivative and squared radius are rational; so is
the whole Jacobi operator.

`Score.Code` expresses the guarantee for a rational array.
`Score.Paired` is a variant for reflection-symmetric states
of bounded angular degree d (and same even/odd angular parity as d).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage

def bulk : Orbital → Orbital := sobOp 2

/-- The two vertical forces: y or −∂. -/
def push (der : Bool) (u : Orbital) : Orbital :=
  ((1:K)/2) •
    ((kCreate U 0 u - kCreate U 1 u) + sign der • (kAnnih U 0 u - kAnnih U 1 u))

/-- A modified oscillator for testing against the sign.
In the stress commutator, modification by a multiplication
operator has no effect. -/
def pen (a : K) (u : Orbital) : Orbital :=
  bulk u - a • u - (0.42:K) • Zbar (Zop u)

namespace Score

abbrev Table := ℕ → ℕ → ℚ

/-- m, m−2, …, −m. -/
def line (m : ℕ) (t : K) := ∃ i : ℕ, i ≤ m ∧ t = m - 2*(i:K)

def factor (i j : ℕ) : K := K.sqrt ((i.factorial : K) * j.factorial)

/-- Rational code f for the coefficients, with two support bounds. -/
structure Code (n : ℕ) (P : K → Prop) (u : Orbital) (f : Table) : Prop where
  soft : SoftZ u
  coeff (i j : ℕ) : cf u i j = (factor i j * f i j : K)
  loc (p q : K) : cf u p q ≠ 0 → max p q < n ∧ P (p-q)

/-- Version of degree m with specified mirror parity. -/
structure Paired (n m : ℕ) (o : Bool) (u : Orbital) (f : Table) : Prop extends
    Code n (line m) u f where
  parity : Parity o u

variable {n : ℕ} {P : K → Prop} {u v : Orbital} {f g : Table}

theorem factor_sq (i j) : factor i j ^ 2 = (i.factorial : K) * j.factorial :=
  K.sq_sqrt (by positivity)

theorem factor_comm (i j) : factor i j = factor j i := by unfold factor; rw [mul_comm]

theorem factor_succ (i j) : factor (i+1) j = K.sqrt (i+1) * factor i j := by
  rw [factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,K.sqrt_mul (by positivity)]
  rfl

theorem line_up {m x} (h : line m x) : line (m+1) (x+1) :=
  let ⟨i,l,e⟩ := h
  ⟨i,l.trans (Nat.le_succ _),by rw [e,Nat.cast_succ]; karith⟩

theorem line_neg {m x} (h : line m x) : line m (-x) :=
  let ⟨i,l,e⟩ := h
  ⟨m-i,Nat.sub_le ..,by rw [e,Nat.cast_sub l]; karith⟩

theorem line_down {m x} (h : line m x) : line (m+1) (x-1) := by
  rw [show x-1 = -(-x+1) by karith]
  exact line_neg (line_up (line_neg h))

def scale (a : ℚ) (f : Table) : Table := fun i j => a * f i j

namespace Code

theorem mono (h : Code n P u f) {k : ℕ} {Q : K → Prop} (hle : n ≤ k)
    (hq : ∀ x, P x → Q x) : Code k Q u f :=
  ⟨h.soft,h.coeff,fun _ _ ne =>
    let ⟨l,i⟩ := h.loc _ _ ne
    ⟨l.trans_le (Nat.cast_le.mpr hle),hq _ i⟩⟩

theorem scale (h : Code n P u f) (a : ℚ) :
    Code n P ((a:K) • u) (Score.scale a f) where
  soft := soft_real _ h.soft
  coeff i j := by
    rw [cf_real,h.coeff,KC.smul_def,← KC.ofK_mul,Score.scale,Rat.cast_mul,mul_left_comm]
  loc p q ne := h.loc _ _ fun z => ne (by rw [cf_real,z,smul_zero])

theorem sub (h : Code n P u f) (k : Code n P v g) :
    Code n P (u-v) (f-g) where
  soft := soft_sub h.soft k.soft
  coeff i j := by
    rw [cf_sub,h.coeff,k.coeff,← KC.ofK_sub,Pi.sub_apply,Pi.sub_apply,Rat.cast_sub,mul_sub]
  loc p q ne := by
    by_cases z : cf u p q = 0
    · exact k.loc _ _ fun y => ne (by rw [cf_sub,z,y,sub_self])
    · exact h.loc _ _ z

theorem add (h : Code n P u f) (k : Code n P v g) :
    Code n P (u+v) (f+g) := by
  simpa [show Score.scale (-1) g = -g by funext i j; exact neg_one_mul _] using h.sub (k.scale (-1))

/-- Coefficient multiplier. -/
theorem mult (h : Code n P u f) {a : K → K → K} (b : Table)
    (soft : SoftZ v) (hv : ∀ p q, Occ p → Occ q → cf v p q = a p q • cf u p q)
    (ha : ∀ i j : ℕ, a i j = b i j) :
    Code n P v (fun i j => b i j * f i j) where
  soft := soft
  coeff i j := by
    rw [hv _ _ (.natCast _) (.natCast _),h.coeff,KC.smul_def,← KC.ofK_mul,ha,Rat.cast_mul,mul_left_comm]
  loc p q ne := h.loc _ _ fun z => ne (by
    rw [hv _ _ (valid_cf ne).1 (valid_cf ne).2,z,smul_zero])

end Code

/-! ## Ladders -/

def raise (f : Table) : Table :=
  fun i j => if i = 0 then 0 else f (i-1) j

def lower (f : Table) : Table :=
  fun i j => (i+1) * f (i+1) j

def flip (f : Table) : Table := fun i j => f j i

def raise' (f : Table) : Table := flip (raise (flip f))
def lower' (f : Table) : Table := flip (lower (flip f))

variable [Stage]

theorem M_raise (h : SoftZ u) :
    M (kCreate U 0 (M u)) = kCreate U 1 u :=
  have s := softZ_kCreate U 0 (soft_M h)
  cf_ext (soft_M s) (softZ_kCreate _ _ h) fun p q _ _ => by
    rw [cf_M s,cf_create0 (soft_M h),cf_M h,cf_create1 h]

theorem M_lower (h : SoftZ u) :
    M (kAnnih U 0 (M u)) = kAnnih U 1 u :=
  have s := softZ_kAnnih U 0 (soft_M h)
  cf_ext (soft_M s) (softZ_kAnnih _ _ h) fun p q _ _ => by
    rw [cf_M s,cf_annih0 (soft_M h),cf_M h,cf_annih1 h]

namespace Code

variable {Q : K → Prop}

theorem mirror (h : Code n P u f) (w : ∀ x, P x → Q (-x)) :
    Code n Q (M u) (flip f) where
  soft := soft_M h.soft
  coeff i j := by rw [cf_M h.soft,h.coeff,factor_comm]; rfl
  loc p q ne := by
    rw [cf_M h.soft] at ne
    obtain ⟨l,k⟩ := h.loc _ _ ne
    rw [max_comm,←neg_sub]
    exact ⟨l,w _ k⟩

theorem create0 (h : Code n P u f) (w : ∀ x, P x → Q (x+1)) :
    Code (n+1) Q (kCreate U 0 u) (raise f) where
  soft := softZ_kCreate _ _ h.soft
  coeff i j := by
    rw [cf_create0 h.soft]
    cases i with
    | zero => simp [raise]
    | succ i =>
      rw [Nat.cast_succ,add_sub_cancel_right,h.coeff,KC.smul_def,← KC.ofK_mul,
        factor_succ,mul_assoc]
      rfl
  loc p q ne := by
    obtain ⟨l,k⟩ := h.loc (p-1) q fun z => ne (by rw [cf_create0 h.soft,z,smul_zero])
    rw [Nat.cast_succ,show p-q = p-1-q+1 by karith]
    obtain ⟨l,r⟩ := max_lt_iff.mp l
    exact ⟨max_lt (by karith [l]) (by karith [r]),w _ k⟩

theorem annih0 (h : Code n P u f) (w : ∀ x, P x → Q (x-1)) :
    Code (n+1) Q (kAnnih U 0 u) (lower f) where
  soft := softZ_kAnnih _ _ h.soft
  coeff i j := by
    rw [cf_annih0 h.soft,← Nat.cast_succ,h.coeff,KC.smul_def,← KC.ofK_mul,
      factor_succ,Nat.cast_succ,← mul_assoc,← mul_assoc,← sq,K.sq_sqrt (by positivity),
      lower,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,mul_comm _ (factor i j),
      mul_assoc]
  loc p q ne := by
    obtain ⟨l,k⟩ := h.loc (p+1) q fun z => ne (by rw [cf_annih0 h.soft,z,smul_zero])
    rw [Nat.cast_succ,show p-q = p+1-q-1 by karith]
    obtain ⟨l,r⟩ := max_lt_iff.mp l
    exact ⟨max_lt (by karith [l]) (by karith [r]),w _ k⟩

theorem back (h : Code n P u f) :
    Code n (fun y => P (-y)) (M u) (flip f) :=
  h.mirror fun x hx => by simpa only [neg_neg]

theorem create1 (h : Code n P u f) (w : ∀ x, P x → Q (x-1)) :
    Code (n+1) Q (kCreate U 1 u) (raise' f) := by
  rw [← M_raise h.soft]
  apply mirror (P := fun y => Q (-y)) _ (fun _ k => k)
  exact h.back.create0 fun x hx => (show -x-1 = -(x+1) by karith) ▸ w _ hx

theorem annih1 (h : Code n P u f) (w : ∀ x, P x → Q (x+1)) :
    Code (n+1) Q (kAnnih U 1 u) (lower' f) := by
  rw [← M_lower h.soft]
  apply mirror (P := fun y => Q (-y)) _ (fun _ k => k)
  exact h.back.annih0 fun x hx => (show -x+1 = -(x-1) by karith) ▸ w _ hx

end Code

/-! ## Jacobi -/

def harmonic : ℕ → ℚ
  | 0 => 0
  | i+1 => harmonic i + (1/2)/(i+1)

theorem diag_rat (i : ℕ) : diag i = harmonic i := by
  induction i with
  | zero => simp [harmonic]
  | succ i ih =>
    rw [Nat.cast_succ, diag_succ (.natCast _), ih, harmonic]
    simp

variable {p q : K}

theorem hop_full (hp : Occ p) (hq : Occ q) :
    hop p q = (4*(max p q + 1))⁻¹ * (K.sqrt (p+1)*K.sqrt (q+1)) := by
  wlog h : q ≤ p generalizing p q
  · rw [hop_flip q p,max_comm,mul_comm (K.sqrt (p+1))]
    exact this hq hp (le_of_not_ge h)
  have e := hop_m (hp.sub hq h) hq
  rw [ratio,sub_add_cancel] at e
  rw [max_eq_left h,e]
  have l := hp.sqrt_up
  have r := K.sqrt_pos.mp l
  field_simp
  rw [K.sq_sqrt r.le]

def dg (f : Table) : Table := fun i j =>
  harmonic (max i j) * f i j

def up (f : Table) : Table := fun i j =>
  (4 * (max i j : ℕ) : ℚ)⁻¹ * raise (raise' f) i j

def down (f : Table) : Table := fun i j =>
  (4 * ((max i j : ℕ)+1 : ℚ))⁻¹ * lower (lower' f) i j

theorem Code.diagnose (h : Code n P u f) :
    Code n P (Dg u) (dg f) :=
  h.mult _ (soft_Dg h.soft) (fun p q _ _ => cf_Dg h.soft p q)
    (fun i j => by rw [← Nat.cast_max, diag_rat])
theorem Code.upward (h : Code n P u f) :
    Code (n+2) P (Up u) (up f) := by
  have k := h.create1 (Q := fun y => P (y+1)) fun x hx => by rwa [sub_add_cancel]
  refine (k.create0 (Q := P) (fun _ hx => hx)).mult (a := fun p q => (4 * max p q)⁻¹)
    _ (soft_Up h.soft) ?_ ?_
  · intro p q _ _
    rw [cf_Up h.soft,cf_create0 k.soft,cf_create1 h.soft]
    by_cases z : cf u (p-1) (q-1) = 0
    · simp [z]
    rw [hop_full (valid_cf z).1 (valid_cf z).2, ← max_add_add_right,sub_add_cancel,
      sub_add_cancel, mul_smul,mul_smul]
  · intro i j; simp

theorem Code.downward (h : Code n P u f) :
    Code (n+2) P (Down u) (down f) := by
  have k := h.annih1 (Q := fun y => P (y-1)) fun x hx => by rwa [add_sub_cancel_right]
  refine (k.annih0 (Q := P) (fun _ hx => hx)).mult (a := fun p q => (4 * (max p q+1))⁻¹)
    _ (soft_Down h.soft) ?_ ?_
  · intro p q hp hq
    rw [cf_Down h.soft,cf_annih0 k.soft,cf_annih1 h.soft,hop_full hp hq,
      mul_smul,mul_smul]
  · intro i j; simp

def secular (f : Table) : Table := dg f + down f + up f

theorem Code.secular (h : Code n P u f) :
    Code (n+2) P (J u) (Score.secular f) := by
  rw [J_matrix]
  exact ((h.diagnose.mono (Nat.le_add_right ..) (fun _ j => j)).add h.downward).add h.upward

end Score

/-! ## Parity -/

def rings (u : Orbital) := Zbar (Zop u)

theorem rings_apply (u) (y) : rings u y = pairZ y y • u y := by
  rw [rings,Zbar,Zop,←mul_assoc,mul_comm _ (z y),KC.mul_conj,KC.smul_def,
    ← KC.sq_abs, abs_z, knorm_sq]

variable {u v : Orbital} {o : Bool}

theorem Parity.mulR (h : Parity o u) : Parity o (rings u) := by
  funext y
  change rings u (mirror y) = sign o • rings u y
  have e : u (mirror y) = sign o • u y := congrFun h y
  rw [rings_apply,rings_apply,orth_mirror,e,smul_comm]

theorem Parity.real (h : Parity o u) (c : K) : Parity o (c • u) := by
  rw [Parity,M_real,h,smul_comm]

theorem Parity.sub (h : Parity o u) (k : Parity o v) :
    Parity o (u-v) :=
  show M u - M v = _ by rw [h,k,smul_sub]

theorem Parity.add (h : Parity o u) (k : Parity o v) :
    Parity o (u+v) := by rw [Parity,M_add,h,k,smul_add]

theorem sign_not (o) : sign (!o) = -sign o := by cases o <;> simp

variable [Stage]

theorem soft_bulk (h : SoftZ u) : SoftZ (bulk u) := soft_W 2 h

theorem soft_push (der) (h : SoftZ u) : SoftZ (push der u) :=
  soft_real _ (soft_add (soft_sub (softZ_kCreate _ _ h) (softZ_kCreate _ _ h))
    (soft_real _ (soft_sub (softZ_kAnnih _ _ h) (softZ_kAnnih _ _ h))))

theorem parity_cf (hu : SoftZ u) :
    Parity o u ↔ ∀ p q, cf u q p = sign o • cf u p q :=
  ⟨fun h p q => by rw [← cf_M hu,h,cf_real],
    fun h => cf_ext (soft_M hu) (soft_real _ hu)
      (fun p q _ _ => by rw [cf_M hu,cf_real,h])⟩

theorem Parity.bulk (h : Parity o u) (s : SoftZ u) :
    Parity o (bulk u) :=
  (parity_cf (soft_bulk s)).mpr fun p q => by
    rw [Point.bulk,cf_W _ s,cf_W _ s,(parity_cf s).mp h p q,smul_comm, add_comm]

theorem Parity.J (h : Parity o u) (s : SoftZ u) :
    Parity o (J u) := by rw [Parity,← J_M s,h,jac_J.map_real s]

theorem cf_push (s : SoftZ u) (der p q) :
    cf (push der u) p q =
      ((1:K)/2) • ((K.sqrt p • cf u (p-1) q - K.sqrt q • cf u p (q-1)) +
        sign der • (K.sqrt (p+1) • cf u (p+1) q - K.sqrt (q+1) • cf u p (q+1))) := by
  rw [push,cf_real,cf_add,cf_sub,cf_real,cf_sub,cf_create0 s,cf_create1 s,
    cf_annih0 s,cf_annih1 s]
theorem Parity.force (h : Parity o u) (s : SoftZ u) (der) :
    Parity (!o) (push der u) :=
  (parity_cf (soft_push der s)).mpr fun p q => by
    have sw := (parity_cf s).mp h
    rw [cf_push s,cf_push s, sw p (q-1),sw (p-1) q,sw p (q+1),sw (p+1) q,sign_not]
    simp only [KC.smul_def, KC.ofK_neg]
    karith

namespace Score

/-! ## Paired calculations -/

def residuals (e : ℚ) (f : Table) := secular f - scale e f

def B (f : Table) : Table := fun i j => (1+(i+j:ℚ))*f i j

def force (der : Bool) (f : Table) : Table :=
  let lo := lower f - lower' f
  scale (1/2) ((raise f - raise' f) + scale (if der then -1 else 1) lo)

def ringsTable (f : Table) : Table :=
  let zf := raise f - lower' f
  lower zf - raise' zf

def pens (a : ℚ) (f : Table) : Table :=
  B f - scale a f - scale 0.42 (ringsTable f)

namespace Paired

variable {n m : ℕ} {f g : Table}

section
omit [Stage]

theorem upsize (h : Paired n m o u f) {k} (le : n ≤ k) :
    Paired k m o u f :=
  ⟨h.mono le (fun _ x => x), h.parity⟩

theorem sub (h : Paired n m o u f) (k : Paired n m o v g) :
    Paired n m o (u-v) (f-g) :=
  ⟨h.toCode.sub k.toCode,h.parity.sub k.parity⟩
theorem scale (h : Paired n m o u f) (a : ℚ) :
    Paired n m o ((a:K) • u) (scale a f) :=
  ⟨h.toCode.scale a,h.parity.real _⟩

end

theorem res (h : Paired n m o u f) (e : ℚ) :
    Paired (n+2) m o (residual (e:K) u) (residuals e f) :=
  sub ⟨h.secular,h.parity.J h.soft⟩ ((h.upsize (Nat.le_add_right ..)).scale e)

theorem number (h : Paired n m o u f) :
    Paired n m o (bulk u) (B f) := by
  refine ⟨h.mult _ (soft_bulk h.soft) (fun p q _ _ => cf_W 2 h.soft p q) ?_,
    h.parity.bulk h.soft⟩
  intro i j
  rw [wt_two (by positivity)]
  simp

theorem forcing (h : Paired n m o u f) (der) :
    Paired (n+1) (m+1) (!o) (push der u) (force der f) := by
  refine ⟨?_,h.parity.force h.soft _⟩
  rw [push,
    show ((1:K)/2) = ((1/2:ℚ):K) by simp,
    show sign der = ((if der then -1 else 1 : ℚ) : K) by cases der <;> simp]
  exact (((h.create0 (fun _ => line_up)).sub (h.create1 (fun _ => line_down))).add
    (((h.annih0 (fun _ => line_down)).sub (h.annih1 (fun _ => line_up))).scale _)).scale _

theorem radial (h : Paired n m o u f) :
    Paired (n+2) m o (rings u) (ringsTable f) := by
  refine ⟨?_,h.parity.mulR⟩
  rw [rings,Zbar_eq,Zop_eq]
  let p := fun y => line m (y-1)
  have inc : ∀ x, line m x → p (x+1) := fun _ l => by simpa [p]
  have k := (h.create0 inc).sub (h.annih1 inc)
  have dec : ∀ x, p x → line m (x-1) := fun _ l => l
  exact (k.annih0 dec).sub (k.create1 dec)

theorem penalty (h : Paired n m o u f) (a : ℚ) :
    Paired (n+2) m o (pen (a:K) u) (pens a f) := by
  rw [pen,← Rat.cast_ofScientific]
  exact ((h.number.sub (h.scale a)).upsize (Nat.le_add_right ..)).sub (h.radial.scale _)

end Paired

/-! ## Scalar products -/

def total (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => total f i + f i

def play (f : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  (if j < i then 2 else 1) * f i j

def tabulate (n m : ℕ) (h : Table) : ℚ :=
  total (fun k => total (fun j => play h (m-2*k+j) j) n) (m/2+1)

def pairing (n m : ℕ) (f g : Table) : ℚ :=
  tabulate n m (fun i j => (i.factorial*j.factorial : ℕ) * (f i j * g i j))

def normSq (n m : ℕ) (f : Table) : ℚ := pairing n m f f

def chart (m : ℕ) (x : Grid) : Grid := (m-2*x.1+x.2,x.2)

def top (n m : ℕ) := ((Finset.range (m/2+1)) ×ˢ (Finset.range n)).image (chart m)
def bottom (n m : ℕ) := ((top n m).filter (fun x => x.2 < x.1)).image Prod.swap

variable {n m i j : ℕ}

section
omit [Zoom] [Stage]

theorem total_eq (f : ℕ → ℚ) (n) : total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ,total,ih]

theorem tabulate_sum (n m) (f) :
    tabulate n m f = ∑ x ∈ top n m, play f x.1 x.2 := by
  rw [top,Finset.sum_image,Finset.sum_product]
  · simp only [tabulate,total_eq]; rfl
  · intro x hx y hy e
    have hx' := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_product.mp hy).1
    obtain ⟨h,h'⟩ := Prod.mk.inj e
    exact Prod.ext (by omega) h'

theorem disjoint_bottom (n m) : Disjoint (top n m) (bottom n m) := by
  apply Finset.disjoint_left.mpr
  intro z hz h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp hz
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have := (Finset.mem_filter.mp hx).2
  omega

end

omit [Stage] in
theorem line_nat (h : line m ((i:K)-j)) :
    ∃ k, k ≤ m ∧ i + 2*k = m+j :=
  let ⟨k,l,e⟩ := h
  ⟨k,l,by exact_mod_cast (show (i:K)+2*k=m+(j:K) by karith [e])⟩

omit [Stage] in
theorem top_mem (h : line m ((i:K)-j)) (s : j < n) (l : j ≤ i) : (i,j) ∈ top n m :=
  let ⟨k,_,e⟩ := line_nat h
  Finset.mem_image.mpr ⟨(k,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr s⟩,Prod.ext (show m-2*k+j=i by omega) rfl⟩

variable {f g : Table}

omit [Stage] in
theorem Paired.holds (h : Paired n m o u f) :
    Holds (top n m ∪ bottom n m) u := by
  intro p q ne
  obtain ⟨hp,hq⟩ := valid_cf ne
  obtain ⟨l,c⟩ := h.loc _ _ ne
  obtain ⟨⟨i,j⟩,t,e⟩ := tile_cover hp hq l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := max_lt_iff.mp (tile_mem.mp t)
  refine ⟨(i,j),Finset.mem_union.mpr ?_,rfl⟩
  rcases le_or_gt j i with r|r
  · exact .inl (top_mem c b r)
  · exact .inr (Finset.mem_image.mpr ⟨(j,i),
      Finset.mem_filter.mpr ⟨top_mem (by rw [←neg_sub]; exact line_neg c) a r.le,r⟩,rfl⟩)

theorem Paired.kip {l r : ℕ} (h : Paired l r o u f) (k : Paired n m o v g) :
    kip2 u v = (pairing n m f g : K) := by
  rw [k.holds.kip k.soft u, Finset.sum_union (disjoint_bottom ..),
    bottom,Finset.sum_image Prod.swap_injective.injOn, Finset.sum_filter,
    ← Finset.sum_add_distrib, pairing, tabulate_sum,Rat.cast_sum,KC.ofK_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  have dup : conj (cf u j i) * cf v j i = conj (cf u i j) * cf v i j := by
    rw [(parity_cf h.soft).mp h.parity i j,(parity_cf k.soft).mp k.parity i j]
    cases o <;> simp
  have cell : conj (cf u i j) * cf v i j =
      ((((i.factorial*j.factorial : ℕ) * (f i j * g i j) : ℚ) : K) : KC) := by
    rw [h.coeff,k.coeff,KC.conj_ofK,←KC.ofK_mul,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,
      Nat.cast_mul,mul_mul_mul_comm,←sq,factor_sq]
  simp only [Prod.swap_prod_mk, dup, cell,play]
  split_ifs
  · rw [two_mul,Rat.cast_add,KC.ofK_add]
  · rw [one_mul,add_zero]

theorem Paired.norm (h : Paired n m o u f) : knorm2 u^2 = (normSq n m f : K) := by
  rw [← kip_re h.soft,h.kip h,KC.ofK_re]
  rfl

/-! ## Entering codes

Take two arrays a,b for angular jumps m and m−2.
We use this at m=0,1,2.
-/

def trim (m : ℕ) (o : Bool) (a b : ℕ → ℚ) (d k : ℕ) : ℚ :=
  if d=0 ∧ o then 0 else
  if d=m then a k else
  if d+2=m then b k else 0

def enter (n m : ℕ) (o : Bool) (a b : ℕ → ℚ) : Table :=
  fun i j => if max i j < n then
    let t := trim m o a b ((i-j)+(j-i)) (min i j)
    if o ∧ i < j then -t else t
  else 0

def perform (n : ℕ) (f : Table) :=
  finiteWave (tile n) fun x => (factor x.1 x.2 * f x.1 x.2 : K)

omit [Stage] in
theorem holds_cast (h : Holds (tile n) u) (ne : cf u i j ≠ 0) : max i j < n :=
  let ⟨_,l,e⟩ := h _ _ ne
  tile_mem.mp (loc_inj (a₂ := (i,j)) e ▸ l)

theorem coeff_perform (h : ∀ i j, f i j ≠ 0 → max i j < n) (i j : ℕ) :
    cf (perform n f) i j = (factor i j * f i j : K) := by
  by_cases l : max i j < n
  · exact cf_finite (x := (i,j)) _ (tile_mem.mpr l)
  have z : f i j = 0 := of_not_not (mt (h i j) l)
  rw [z,Rat.cast_zero,mul_zero,KC.ofK_zero]
  exact of_not_not (fun ne => l (holds_cast (holds_finite (tile n) _) ne))

omit [Stage] in
theorem tile_swap (h : Holds (tile n) u) (p q : K)
    (ne : cf u p q ≠ 0 ∨ cf u q p ≠ 0) :
    ∃ i j : ℕ, p=i ∧ q=j := by
  rcases ne with l|l
  · obtain ⟨_,_,e⟩ := h _ _ l
    exact ⟨_,_,Prod.mk.inj e.symm⟩
  · obtain ⟨_,_,e⟩ := h _ _ l
    exact ⟨_,_,(Prod.mk.inj e.symm).symm⟩

theorem paired_perform (h : ∀ i j, f i j ≠ 0 → max i j < n)
    (line' : ∀ i j, f i j ≠ 0 → line m ((i:K)-j))
    (swap : ∀ i j, f j i = if o then -f i j else f i j) :
    Paired n m o (perform n f) f := by
  have l : Holds (tile n) (perform n f) := holds_finite _ _
  have s : SoftZ (perform n f) := soft_finite ..
  refine ⟨⟨s,coeff_perform h,?_⟩,(parity_cf s).mpr ?_⟩
  · intro p q ne
    obtain ⟨i,j,rfl,rfl⟩ := tile_swap l p q (.inl ne)
    refine ⟨by exact_mod_cast holds_cast l ne,line' _ _ ?_⟩
    exact fun z => ne (by rw [coeff_perform h,z,Rat.cast_zero,mul_zero,KC.ofK_zero])
  · intro p q
    by_cases b : cf (perform n f) p q ≠ 0 ∨ cf (perform n f) q p ≠ 0
    · obtain ⟨i,j,rfl,rfl⟩ := tile_swap l p q b
      rw [coeff_perform h,coeff_perform h,swap i j,factor_comm]
      cases o <;> simp
    · push Not at b
      rw [b.1,b.2,smul_zero]

omit [Stage] in
theorem trim_line {a b} {k}
    (h : trim m o a b ((i-j)+(j-i)) k ≠ 0) : line m ((i:K)-j) := by
  obtain ⟨d,l,e⟩ : ∃ d ≤ m, i + 2*d = m+j := by
    unfold trim at h
    split at h
    · contradiction
    split at h
    · rcases le_total j i with _|_
      · exact ⟨0,by omega⟩
      · exact ⟨m,by omega⟩
    split at h
    · rcases le_total j i with _|_
      · exact ⟨1,by omega⟩
      · exact ⟨m-1,by omega⟩
    · contradiction
  have r : (i:K) + 2*d = (m:K)+j := by exact_mod_cast e
  exact ⟨d,l,by karith [r]⟩

theorem enter_ok (n m o a b) :
    Paired n m o (perform n (enter n m o a b)) (enter n m o a b) := by
  apply paired_perform
  · intro i j ne
    exact of_not_not fun h => ne (ite_eq_right h)
  · intro i j ne
    refine trim_line (k := min i j) (a := a) (b := b) (o := o) (fun h => ne ?_)
    simp [enter,h]
  · intro i j
    unfold enter
    rw [max_comm,min_comm, add_comm (j-i)]
    cases o with
    | false => simp
    | true =>
      rcases lt_trichotomy i j with l|rfl|l
      · simp [l,l.not_gt]
        split <;> simp
      · simp [trim]
      · simp [l,l.not_gt]
        split <;> simp

end Score

/-! ## Trial certificate

Two approximate eigenvectors `u`: radial (o=false) and vertical
(o=true). Also one approximate second eigenvector in the radial
sector, for counting. For the first two, we include approximate
responses to `push` forcing. Their values allow us to certify
the sign of the stress. We also supply a function `h` to test
against y times the orbital (without applying sign), in order
to efficiently bound a signed first moment from below.
-/

def Avoid (m : ℕ) (u : Orbital) : Prop := ∀ p q, cf u p q ≠ 0 → |p-q| ≠ m

def start (o : Bool) : ℚ := if o then 0.38526 else -0.11613
def gain (o : Bool) : ℚ := if o then -(1/256) else 1/2
def charge (o : Bool) : ℚ := if o then 0.8 else 0.4
def loss (o : Bool) : ℚ := if o then 1.562 else 0.23

structure Sample (o : Bool) (e : K) (u : Orbital) : Prop where
  soft : SoftZ u
  sector : Sector o.toNat u
  parity : Parity o u
  norm : knorm2 u ∈ Set.Icc 0.999 1.001
  error : sob 4 (residual e u) ≤ 1e-16

structure Try (o der : Bool) (e : K) (u w : Orbital) : Prop where
  soft : SoftZ w
  avoid : Avoid o.toNat w
  sob_le : sob 2 w ≤ 1000
  error : sob 2 (residual e w - (gain o : K) • push der u) ≤ 1e-10

structure Trial (o : Bool) (e : K) (u w t h : Orbital) : Prop where
  approx : |e - start o| ≤ 1e-5
  sample : Sample o e u
  pos : Try o false e u w
  der : Try o true e u t
  pen_le : knorm2 (pen (charge o) u) ≤ 0.12
  length : knorm2 t ≤ 0.49
  cost : knorm2 (w - pen (charge o) t - push false u) ≤ loss o
  witness : SoftZ h
  key : (loss o : K) + 0.08 ≤
    2 * (kip2 (push false u) h).re - 1.002 * knorm2 h ^ 2 - 0.25 * knorm2 (push false h) ^ 2

theorem sob_four (h : SoftZ u) : sob 4 u = knorm2 (bulk (bulk u)) := by
  have e : sobOp 4 u = bulk (bulk u) :=
    cf_ext (soft_W 4 h) (soft_bulk (soft_bulk h)) fun p q hp hq => by
      have l := add_nonneg hp.nn hq.nn
      rw [bulk,cf_W _ h,cf_W _ (soft_W 2 h),cf_W _ h,wt_four l,wt_two l,sq,mul_smul]
  rw [sob,e]

omit [Stage] in
theorem loss_nn (o) : 0 ≤ (loss o : K) := by
  apply Rat.cast_nonneg.mpr
  cases o <;> norm_num [loss]

end
end

noncomputable section

namespace Score
open Pack ZoomCalc
open scoped Stage

structure Input where
  power : ℕ
  row : List ℤ
  row' : List ℤ := []

def Input.table (d : Input) (n m : ℕ) (o : Bool) : Table :=
  let read (l : List ℤ) i := ((l[i]?.getD 0 : ℤ) : ℚ) / 10 ^ d.power
  enter n m o (read d.row) (read d.row')

@[mk_iff] structure Single (n m : ℕ) (e r : ℚ) (f : Table) : Prop where
  approx : |e-r| ≤ 1e-5
  norm : 0.999^2 ≤ normSq n m f ∧ normSq n m f ≤ 1.001^2
  error : normSq (n+2) m (B (B (residuals e f))) ≤ (1e-16)^2

@[mk_iff] structure Side (n m : ℕ) (der : Bool) (e a : ℚ) (f g : Table) : Prop where
  bound : normSq n (m+1) (B g) ≤ 1000^2
  error : normSq (n+2) (m+1)
    (B (residuals e g - scale a (force der f))) ≤ (1e-10)^2

@[mk_iff] structure Check (o : Bool) (n : ℕ) (e : ℚ) (f g k s : Table) : Prop where
  single : Single n o.toNat e (start o) f
  pos : Side n o.toNat false e (gain o) f g
  der : Side n o.toNat true e (gain o) f k
  pen_le : normSq (n+2) o.toNat (pens (charge o) f) ≤ 0.12^2
  length : normSq n (o.toNat+1) k ≤ 0.49^2
  cost : normSq (n+2) (o.toNat+1)
    (g - pens (charge o) k - force false f) ≤ (loss o)^2
  key : loss o + 0.08 ≤
    2 * pairing 8 (o.toNat+1) (force false f) s -
    1.002 * normSq 8 (o.toNat+1) s -
    0.25 * normSq 9 (o.toNat+1+1) (force false s)

section

variable [Zoom] {o : Bool} {n : ℕ} {e r : ℚ} {u w t h : Orbital} {f g k s : Table}
theorem line_low {x} (hx : line o.toNat x) : |x| = (o.toNat:K) := by
  obtain ⟨i,l,rfl⟩ := hx
  cases o <;>
    simp only [Bool.toNat_false,Bool.toNat_true] at l ⊢ <;> interval_cases i <;> norm_num

theorem line_extra {x} (hx : line (o.toNat+1) x) : |x| ≠ (o.toNat:K) := by
  obtain ⟨i,l,rfl⟩ := hx
  cases o <;>
    simp only [Bool.toNat_false,Bool.toNat_true] at l ⊢ <;> interval_cases i <;> norm_num

variable [Stage]

theorem Single.sound (c : Single n o.toNat e r f) (hu : Paired n o.toNat o u f) :
    |(e:K)-r| ≤ 1e-5 ∧ Sample o e u := by
  refine ⟨?_,⟨hu.soft,fun _ _ ne => line_low (hu.loc _ _ ne).2,hu.parity,⟨?_,?_⟩,?_⟩⟩
  · rw [← Rat.cast_ofScientific]; exact_mod_cast c.approx
  · apply le_of_sq_le_sq _ (knorm2_nonneg _)
    rw [hu.norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.norm.1
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hu.norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.norm.2
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sob_four (hu.res e).soft,(hu.res e).number.number.norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.error

theorem Side.sound {der} (c : Side n o.toNat der e (gain o) f g)
    (hu : Paired n o.toNat o u f) (hw : Paired n (o.toNat+1) (!o) w g) :
    Try o der e u w := by
  refine ⟨hw.soft,fun _ _ ne => line_extra (hw.loc _ _ ne).2,?_,?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sob,← bulk,hw.number.norm]
    exact_mod_cast c.bound
  · apply le_of_sq_le_sq _ (by norm_num)
    have a := ((hu.forcing der).upsize (Nat.le_succ _)).scale (gain o)
    rw [sob,← bulk,((hw.res e).sub a).number.norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.error

theorem Check.sound (c : Check o n e f g k s)
    (hu : Paired n o.toNat o u f)
    (hw : Paired n (o.toNat+1) (!o) w g)
    (ht : Paired n (o.toNat+1) (!o) t k)
    (hh : Paired 8 (o.toNat+1) (!o) h s) :
    Trial o e u w t h := by
  obtain ⟨a,b⟩ := c.single.sound hu
  refine ⟨a,b,c.pos.sound hu hw,c.der.sound hu ht,?_,?_,?_,hh.soft,?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [(hu.penalty _).norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.pen_le
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [ht.norm]
    rw [← Rat.cast_ofScientific]; exact_mod_cast c.length
  · apply le_of_sq_le_sq _ (loss_nn _)
    have i := (hw.upsize (Nat.le_add_right n 2)).sub (ht.penalty (charge o))
    rw [(i.sub ((hu.forcing false).upsize (Nat.le_succ _))).norm]
    exact_mod_cast c.cost
  · rw [(hu.forcing false).kip hh, KC.ofK_re,hh.norm,(hh.forcing false).norm]
    rw [← Rat.cast_ofScientific,← Rat.cast_ofScientific 1002,← Rat.cast_ofScientific 25]
    exact_mod_cast c.key

theorem Input.play (d : Input) (n m o) :
    Paired n m o (perform n (d.table n m o)) (d.table n m o) :=
  enter_ok ..

theorem one (n e) (d : Input)
    (k : Single n 0 e 0.38155 (d.table n 0 false)) :
    ∃ e u, |e - 0.38155| ≤ 1e-5 ∧ Sample false e u := by
  rw [← Rat.cast_ofScientific]
  exact ⟨e,_,Single.sound (o := false) k (d.play _ 0 false)⟩

theorem full (o n e) (a b c d : Input)
    (k : Check o n e (a.table n o.toNat o)
      (b.table n (o.toNat+1) (!o)) (c.table n (o.toNat+1) (!o)) (d.table 8 (o.toNat+1) (!o))) :
    ∃ e u w t h, Trial o e u w t h :=
  ⟨e,_,_,_,_,k.sound (a.play ..) (b.play ..) (c.play ..) (d.play ..)⟩

end

/-! ## Numerical data

States and responses can be generated as follows.

Take radial matrices of size 38 (angular sectors m=0,1,2):
diagonal as in `rdiag`, off-diagonal as in `link`. In each
positive sector use unit cosine combinations for the vertical
axis, that is, take mode m and its mirror with coefficients
1/√2 and (−1)^m/√2. Use lowest eigenvectors as indicated and,
for the response calculations, form the sources by applying
the ladders at our 38 levels in each sector, dropping any terms
outside these levels. Solve against these sources with the
factors `gain`. Here the state was normalized with positive
initial coefficient from the start. Undo the unit angular combinations (so divide
positive-mode coefficients by √2) and divide by `factor`.
Truncate and round.

The witness is just a short polynomial-times-Gaussian test.
(One can look for it variationally using the quadratic test
of `key`.)

Of course only the checks matter. All via kernel reduction.
`power` means divide rows by that power of ten.
-/

namespace Second

def E : ℚ := 3815470948313138857630 / 10^22

def state : Input where
  power := 56
  row := [
    36383309168438279052887461024058237532881066982772138354,
    55527783654268528050890674554174635026096581556640097399,
    -31346509167071917235506232799175874203899503910213600521,
    6144985883627910759022909784263300127541906008987449951,
    -676093117725261472537889455453866885666200726305146490,
    49792545333507154173767765982993433532803591561587948,
    -2695754902156518361143966877511829484861693381419108,
    113744522828863526780430304404160755660616624720009,
    -3892898104608452906206220237705682572162072048364,
    111257848587950954674561961821443533262783307939,
    -2714517385119677032742503475321483358492856121,
    57529158570888711256589108975365312737243357,
    -1073947021230297101839739106684000698387542,
    17863516680161814472918059896761237991159,
    -267310275957258998678311042025986408331,
    3628048774439598454727988211105094243,
    -44976395087285380949012023249698431,
    512382696257889509862496889651752,
    -5392865271909994849739274822037,
    52687384001982445499627764572,
    -479817789902803981551070141,
    4088449839542749872446963,
    -32705527396078952797577,
    246372296341743644103,
    -1752581746833720118,
    11802740594751640,
    -75425137370862,
    458360876294,
    -2654085918,
    14670080,
    -77535,
    392]

theorem check :
    Single 32 0 E 0.38155 (state.table 32 0 false) := by
  rw [single_iff]
  decide +kernel

end Second

namespace VerticalTrial

def E : ℚ := 3852664408284242072052 / 10^22

def state : Input where
  power := 56
  row := [
    57340525077465327063069998584802088027237006766541822447,
    -26315530107618374889927279854159915173546907608144630829,
    4861182645910489891091934494606797970507246728799145456,
    -520363618101664152211550013953280501373931769252075175,
    37742881070531683244661164337988826625041876104245701,
    -2024434288362307136829930446857506751292322375620960,
    84910243779979713058116603679567140234069508566349,
    -2894728027414915169866690389525035436236745667710,
    82520970278200823629801558774529404152312105281,
    -2010191207296373186603648409351010340749133585,
    42563858605563979605446125356783263295795770,
    -794264015153603526918388928485655063940494,
    13211320697556622905269096175452852120642,
    -197752911564567020721578953109571891693,
    2685416335983735777418590207228578962,
    -33314805109223912038769623164824279,
    379864281798541922444031809182617,
    -4002119992204006517174774476825,
    39143473202077788125795359818,
    -356902297856252821810868794,
    3044976463407324457055972,
    -24390781835312988559601,
    183991894138193190416,
    -1310710980264711882,
    8839956228904586,
    -56576536847921,
    344344529387,
    -1996993814,
    11055530,
    -58524,
    297]

def pos : Input where
  power := 38
  row := [
    -641676940942745487786339666353508813,
    282601526900040005899818970056878031,
    -52629844705975927381855696899171314,
    5786858119297818288405857695964723,
    -434487103063598836104238774173191,
    24198305981997609336066341633384,
    -1054778905820858911596461124190,
    37362591533496030641070478823,
    -1105835058582188564986676355,
    27939023317847672782141074,
    -612859468390736254930774,
    11833472393954924670049,
    -203425489136433488735,
    3143346585654382828,
    -44015888434418886,
    562476415054533,
    -6599771293369,
    71484432307,
    -718144571,
    6719932]
  row' := [
    -41250017557200434717318630576925477701,
    -64464935497825879503431288912853444322,
    36276744771562697000473806229993665196,
    -7110655096103104806951166872969986902,
    782661335873574470561411775056898811,
    -57674376115959371389869595659748065,
    3124483422218625284418173759468209,
    -131922451884494408210020625165023,
    4518094786514202508001788177193,
    -129213259519474655428014126434,
    3154723863490571687191263068,
    -66903100230024299761124266,
    1249761870316043429608353,
    -20801469537160308440085,
    311473941581719156344,
    -4230138120844187707,
    52473236032590504,
    -598158002039577,
    6299496903778,
    -61582092610,
    561154490,
    -4784317]

def der : Input where
  power := 38
  row := [
    -250991918991468495924414555829185872,
    123797930546319216711084835432846816,
    -24923459940955515625272002467965103,
    2902536392385535079331342232202928,
    -227837252415076461778443525203859,
    13149497631514821233107571003064,
    -590232165987844405385004588190,
    21429112666666619983487868405,
    -647754146550911470807070879,
    16667349694629668789982886,
    -371516355536951991418827,
    7276092526889206429471,
    -126679193203358588668,
    1979966087855378552,
    -28014074957656276,
    361389477028873,
    -4277223910242,
    46699120201,
    -472620369,
    4452858]
  row' := [
    -17843381080932753949772914194219582249,
    -26601877981249415542466560554013658333,
    15062739517575975767553107629410735991,
    -2952639870419698599575245570089172843,
    324663514006444821927106927883895603,
    -23891773401069932979165557369140595,
    1292368364314295440389700544384623,
    -54480405662304913867704638265010,
    1862844938455031302300990055097,
    -53189021467797269767018088352,
    1296485326089813848498927847,
    -27450091151484575125220256,
    511937875754076679458091,
    -8507035518151668549747,
    127175162178699777435,
    -1724382979181793097,
    21355900348192381,
    -243051898650868,
    2555607414660,
    -24943068213,
    226927374,
    -1931680]

def witness : Input where
  power := 10
  row := [
    2055000000,
    -404145188,
    43886691,
    -2898755,
    161374,
    -9092]
  row' := [
    3970000000,
    -6120000000,
    1520000000,
    -196666667,
    15833333,
    -916667,
    41667,
    -1984]

theorem check :
    Check true 32 E
      (state.table 32 1 true)
      (pos.table 32 2 false)
      (der.table 32 2 false)
      (witness.table 8 2 false) := by
  rw [check_iff,single_iff,side_iff,side_iff]
  decide +kernel

end VerticalTrial

namespace Radial

def E : ℚ := -1161263787059961819355 / 10^22

def state : Input where
  power := 45
  row := [
    898688695852753274779929197481550272887269221,
    -417445855333578588593873903310972209724513115,
    65054458378633237808036809870192028603175722,
    -5552867383290979349400305933838231324265485,
    313757950453516909596795715412675382751576,
    -12970049207820956776903535982184863155951,
    417160112708379362461277229400608981214,
    -10883265316933809000700617162234904849,
    237317421596007109016361905831341736,
    -4424087255191508210542103952130964,
    71761532398726798309332433032102,
    -1027218412386187894436097354037,
    13126680706870047095748414605,
    -151199437861656041143103219,
    1582655369142387949313625,
    -15159829882749612572252,
    133690046263930019835,
    -1091178065647393603,
    8281466520956727,
    -58685489271238,
    389737479091,
    -2433748267,
    14333308,
    -79831,
    422,
    -2]

def pos : Input where
  power := 34
  row := [
    6466086964152520704055081230002278,
    -2774361470622045885118158011564379,
    451599706050273732927120535733480,
    -41239460215056401596629801812285,
    2502030641010194992449714601664,
    -110834590070043670424853025864,
    3806260664710016246642044425,
    -105609543905176662274841082,
    2439861511171058946692994,
    -48019423282272479279994,
    819684275966945319599,
    -12311668233701126845,
    164652470343565482,
    -1980123194794841,
    21593517084627,
    -215069034805,
    1968591984,
    -16650144,
    130751]

def der : Input where
  power := 34
  row := [
    2491699642253615499717714997819804,
    -1328379104427238374966793366663658,
    241478763087592188463814149338193,
    -23612917130516650387666926860210,
    1501859588006400980681335698464,
    -68890741887072806068049591509,
    2430658020568463866836739292,
    -68920709422650145141835717,
    1620977798743678865529561,
    -32386625275620208143990,
    560006143156803819643,
    -8505973746325549464,
    114880649586059934,
    -1393677342997849,
    15317499128794,
    -153640011263,
    1415345422,
    -12041040,
    95066]

def witness : Input where
  power := 10
  row := [
    5006316011,
    -725000000,
    91855865,
    -2946278,
    395285,
    0,
    0]

theorem check :
    Check false 26 E
      (state.table 26 0 false)
      (pos.table 26 1 true)
      (der.table 26 1 true)
      (witness.table 8 1 true) := by
  rw [check_iff,single_iff,side_iff,side_iff]
  decide +kernel

end Radial

public theorem trial [Zoom] [Stage] (o) : ∃ e u w t h, Trial o e u w t h := by
  cases o
  · exact full _ 26 Radial.E Radial.state Radial.pos Radial.der Radial.witness Radial.check
  · exact full _ 32 VerticalTrial.E VerticalTrial.state VerticalTrial.pos VerticalTrial.der
      VerticalTrial.witness VerticalTrial.check

public theorem second [Zoom] [Stage] :
    ∃ e u, |e - 0.38155| ≤ 1e-5 ∧ Sample false e u :=
  one _ _ _ Second.check

end Score

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
