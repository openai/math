module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Bend


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

structure Node (n : ℕ) where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
  valid : hi ≤ n

namespace Node
def top (n : ℕ) : Node n := ⟨0,n,Nat.zero_le _,le_rfl⟩

variable {n : ℕ} (J : Node n)

def dia := J.hi - J.lo
lemma length : J.lo + J.dia = J.hi := Nat.add_sub_cancel' J.le
lemma dia_le : J.dia ≤ n := (Nat.sub_le ..).trans J.valid
lemma dia_top (n : ℕ) : (top n).dia = n := Nat.sub_zero _

def ids := Finset.Icc J.lo J.hi
lemma mem {i} : i ∈ J.ids ↔ J.lo ≤ i ∧ i ≤ J.hi := Finset.mem_Icc
lemma lo_mem : J.lo ∈ J.ids := J.mem.mpr ⟨le_rfl,J.le⟩
lemma nonempty : J.ids.Nonempty := ⟨_, J.lo_mem⟩

def divisor := J.ids.gcd n.choose

def c (i) := n.choose i / J.divisor

lemma divides {i} (h : i ∈ J.ids) : J.divisor ∣ n.choose i := Finset.gcd_dvd h
lemma pos {i} (h : i ∈ J.ids) : 0 < n.choose i :=
  Nat.choose_pos ((J.mem.mp h).2.trans J.valid)
lemma divisor_pos : 0 < J.divisor :=
  Nat.pos_of_dvd_of_pos (J.divides J.lo_mem) (J.pos J.lo_mem)

lemma mul_c {i} (h : i ∈ J.ids) : J.divisor * J.c i = n.choose i :=
  Nat.mul_div_cancel' (J.divides h)
lemma c_pos {i} (h : i ∈ J.ids) : 0 < J.c i :=
  Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ (J.mul_c h)) (J.pos h)

/-- Unreduced factors with the desired ratios on the node. -/
private def factor (i) :=
  J.hi.descFactorial (J.hi-i) * (n - J.lo).descFactorial (i - J.lo)

private lemma factor_bound {i} (h : i ∈ J.ids) : J.factor i ≤ n ^ J.dia := by
  obtain ⟨hl,hu⟩ := J.mem.mp h
  have := J.length; have := J.valid
  calc
    _ ≤ J.hi ^ (J.hi-i) * (n - J.lo) ^ (i-J.lo) := Nat.mul_le_mul
      (Nat.descFactorial_le_pow ..) (Nat.descFactorial_le_pow ..)
    _ ≤ n ^ (J.hi-i) * n ^ (i-J.lo) := by gcongr; omega
    _ = _ := by rw [← pow_add, show (J.hi-i)+(i-J.lo) = J.dia by omega]

private lemma factor_eq {i} (h : i ∈ J.ids) :
    J.factor i * n.factorial =
      n.choose i * (J.hi.factorial * (n - J.lo).factorial) := by
  obtain ⟨hl,hu⟩ := J.mem.mp h
  have := J.valid

  rw [factor, ← Nat.factorial_mul_descFactorial (show J.hi-i ≤ J.hi by omega),
    ← Nat.factorial_mul_descFactorial (show i-J.lo ≤ n-J.lo by omega),
    show J.hi-(J.hi-i)=i by omega, show n-J.lo-(i-J.lo)=n-i by omega,
    ← Nat.choose_mul_factorial_mul_factorial (hu.trans this)]
  ring

lemma c_near {i} (h : i ∈ J.ids) : J.c i ≤ n ^ J.dia := by
  have he : n.choose i ∣ J.factor i * J.divisor := by
    have ht : n.choose i ∣ J.ids.gcd (fun t => J.factor i * n.choose t) := by
      refine Finset.dvd_gcd (fun t ht => ⟨J.factor t, ?_⟩)
      apply Nat.eq_of_mul_eq_mul_right n.factorial_pos
      rw [mul_right_comm, J.factor_eq h, mul_assoc _ (J.factor t), J.factor_eq ht]
      ring
    simpa [Finset.gcd_mul_left, divisor] using ht
  have hp : 0 < J.factor i := by
    apply Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ (J.factor_eq h))
    exact Nat.mul_pos (J.pos h) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have le := Nat.le_of_dvd (Nat.mul_pos hp J.divisor_pos) he
  rw [← J.mul_c h, mul_comm (J.factor i)] at le
  exact ((Nat.mul_le_mul_left_iff J.divisor_pos).mp le).trans (J.factor_bound h)

variable {R : Type*} [CommSemiring R] (u v : R)

def summand (i : ℕ) : R := J.c i * u ^ (i-J.lo) * v ^ (J.hi-i)

def val : R := ∑ i ∈ J.ids, J.summand u v i

lemma val_top (n : ℕ) : (top n).val u v = (u+v)^n := by
  let J := top n
  have he : J.divisor = 1 := Nat.eq_one_of_dvd_one <| by
    simpa [J,top] using J.divides J.lo_mem
  have hids : J.ids = Finset.range (n+1) := by
    ext; simp [J,top,ids]
  change J.val u v = _
  rw [val,hids,add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [summand,c,he,Nat.div_one,show J.lo = 0 from rfl,show J.hi = n from rfl,Nat.sub_zero]
  ring

lemma val_leaf (h : J.dia = 0) : J.val u v = 1 := by
  have e : J.hi = J.lo := by have := J.length; omega
  have hids : J.ids = {J.lo} := by simp [ids,e]
  simp [val,hids,summand,e,c,divisor,Nat.div_self (J.pos J.lo_mem)]

section

/-- Left (false) and right (true); default at a leaf, itself. -/
def kid : Bool → Node n
  | false => ⟨J.lo, (J.lo+J.hi)/2, by have := J.le; omega,
      by have := J.le; have := J.valid; omega⟩
  | true => ⟨min ((J.lo+J.hi)/2+1) J.hi, J.hi, min_le_right .., J.valid⟩

variable (b : Bool)

lemma shorter : 2 * (J.kid b).dia ≤ J.dia := by
  have := J.le; cases b <;> simp [kid,dia] <;> omega

def emit := J.dia - (J.kid b).dia

lemma add_emit : (J.kid b).dia + J.emit b = J.dia :=
  Nat.add_sub_cancel' (by have := J.shorter b; omega)

lemma emit_L : (J.kid false).hi + J.emit false = J.hi := by
  have := J.add_emit false
  have := J.length
  have : J.lo + (J.kid false).dia = (J.kid false).hi := (J.kid false).length
  omega

lemma emit_R : J.lo + J.emit true = (J.kid true).lo := by
  have := J.add_emit true
  have := J.length
  have : (J.kid true).lo + (J.kid true).dia = J.hi := (J.kid true).length
  omega

def dx := cond b (J.emit b) 0
def dy := cond b 0 (J.emit b)

lemma steps {i} (h : i ∈ (J.kid b).ids) :
    i-J.lo = J.dx b + (i-(J.kid b).lo) ∧
    J.hi-i = J.dy b + ((J.kid b).hi-i) := by
  obtain ⟨l,r⟩ := (J.kid b).mem.mp h
  cases b
  · rw [show (J.kid false).lo = J.lo from rfl]
    simp [dx,dy]
    have := J.emit_L
    omega
  · rw [show (J.kid true).hi = J.hi from rfl]
    simp [dx,dy]
    have := J.emit_R
    omega

lemma proceeds (t : ℕ) :
    (cond b u v) ^ (t * J.emit b) = u ^ (t * J.dx b) * v ^ (t * J.dy b) := by
  cases b <;> simp [dx,dy]

def pay := (J.kid b).divisor / J.divisor

lemma ids_eq : J.ids = (J.kid false).ids ∪ (J.kid true).ids := by
  have := J.le
  ext i; simp [ids,kid]; omega

lemma ids_disj (h : 0 < J.dia) : Disjoint (J.kid false).ids (J.kid true).ids := by
  have := J.length
  simp [Finset.disjoint_left,ids,kid]; omega

lemma kid_sub : (J.kid b).ids ⊆ J.ids := by
  rw [J.ids_eq]
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma mul_pay : J.divisor * J.pay b = (J.kid b).divisor :=
  Nat.mul_div_cancel' (Finset.dvd_gcd fun _ hi => J.divides (J.kid_sub b hi))

lemma pay_pos : 0 < J.pay b :=
  Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ (J.mul_pay b)) (J.kid b).divisor_pos

lemma pay_c {i} (hi : i ∈ (J.kid b).ids) : J.pay b * (J.kid b).c i = J.c i := by
  apply Nat.eq_of_mul_eq_mul_left J.divisor_pos
  rw [← mul_assoc,J.mul_pay,(J.kid b).mul_c hi,J.mul_c (J.kid_sub b hi)]

def branch (J : Node n) (b : Bool) (u v : R) : R :=
  J.pay b * (J.kid b).val u v * (cond b u v) ^ J.emit b

lemma edge {i} (hi : i ∈ (J.kid b).ids) :
    J.pay b * (J.kid b).summand u v i * (cond b u v) ^ J.emit b = J.summand u v i := by
  rw [summand,summand, ← J.pay_c b hi,Nat.cast_mul,(J.steps b hi).1,(J.steps b hi).2,
    pow_add,pow_add,
    show (cond b u v) ^ J.emit b = u ^ (J.dx b) * v ^ (J.dy b) by
      simpa using J.proceeds u v b 1]
  ring

lemma branch_sum : J.branch b u v = ∑ i ∈ (J.kid b).ids, J.summand u v i := by
  rw [branch,val, Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => J.edge u v b hi)

lemma val_split (h : 0 < J.dia) : J.val u v = J.branch false u v + J.branch true u v := by
  rw [J.branch_sum,J.branch_sum,val,J.ids_eq,Finset.sum_union (J.ids_disj h)]

end

/-! ### Reserve -/

open Real

variable (X Y : ℝ)

def weight (i : ℕ) := log (J.c i) + ↑(i-J.lo) * X + ↑(J.hi-i) * Y

lemma exp_weight {i} (hi : i ∈ J.ids) :
    exp (J.weight X Y i) = J.summand (exp X) (exp Y) i := by
  rw [weight,summand,exp_add,exp_add,exp_nat_mul,exp_nat_mul,
    exp_log (by exact_mod_cast J.c_pos hi)]

def reserve : ℝ := J.ids.sup' J.nonempty (J.weight X Y)

lemma reserve_ge {i} (hi : i ∈ J.ids) : J.weight X Y i ≤ J.reserve X Y :=
  Finset.le_sup' _ hi

lemma reserve_mono {X Y X' Y'} (hx : X ≤ X') (hy : Y ≤ Y') :
    J.reserve X Y ≤ J.reserve X' Y' := by
  refine Finset.sup'_le _ _ fun i hi => le_trans ?_ (J.reserve_ge _ _ hi)
  unfold weight; gcongr

lemma reserve_nonneg {X Y} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ J.reserve X Y := by
  refine le_trans ?_ (J.reserve_ge _ _ J.lo_mem)
  have := log_nonneg (show (1:ℝ) ≤ J.c J.lo by
    exact_mod_cast Nat.succ_le_iff.mpr (J.c_pos J.lo_mem))
  unfold weight; positivity

lemma reserve_near : J.reserve X X ≤ J.dia * (log n + X) := by
  refine Finset.sup'_le _ _ fun i hi => ?_
  obtain ⟨h₁,h₂⟩ := J.mem.mp hi
  have ej : (i-J.lo)+(J.hi-i) = J.dia := by have := J.length; omega
  rw [weight,add_assoc,← add_mul,← Nat.cast_add,ej]
  rw [mul_add, ← log_pow]
  exact add_le_add (log_le_log (by exact_mod_cast J.c_pos hi)
    (by exact_mod_cast J.c_near hi)) le_rfl

lemma reserve_global (n : ℕ) :
    (top n).reserve X Y ≤ n * lse X Y := by
  refine Finset.sup'_le _ _ fun i hi => ?_
  rw [← exp_le_exp, exp_weight _ _ _ hi, exp_nat_mul, exp_lse, ← val_top _ _ n]
  exact Finset.single_le_sum (fun j _ => by unfold summand; positivity) hi

lemma pay_reserve (J : Node n) (b : Bool) (X Y : ℝ) :
    log (J.pay b) + (J.kid b).reserve X Y + J.emit b * (cond b X Y) ≤ J.reserve X Y := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' (J.kid b).nonempty ((J.kid b).weight X Y)
  rw [reserve,e]
  refine le_trans (le_of_eq ?_) (J.reserve_ge _ _ (J.kid_sub b hi))
  apply exp_injective
  rw [exp_add,exp_add,exp_log (by exact_mod_cast J.pay_pos b),
    exp_weight _ _ _ hi, exp_nat_mul, exp_weight _ _ _ (J.kid_sub b hi),
    show exp (cond b X Y) = cond b (exp X) (exp Y) by cases b <;> rfl]
  exact J.edge _ _ b hi

end Node


open Real

variable {n : ℕ}

/-- Statistics of an allocation of q chips to the leaves under J.
In the order: chip count, u-edge exponent, v-edge exponent, scalar log. -/
inductive Stats (J : Node n) : ℕ → ℕ → ℕ → ℝ → Prop where
  | index {i} (hi : i ∈ J.ids) (q) :
      Stats J q (q*(i-J.lo)) (q*(J.hi-i)) (q*log (J.c i))
  | add {q r a b c d p p'} :
      Stats J q a b p → Stats J r c d p' → Stats J (q+r) (a+c) (b+d) (p+p')

namespace Stats
variable {J : Node n} {q a b : ℕ} {p : ℝ}

lemma size (h : Stats J q a b p) : a+b = q * J.dia := by
  induction h with
  | index hi =>
    obtain ⟨l,r⟩ := J.mem.mp hi
    rw [← mul_add]; congr 1; have := J.length; omega
  | add => rw [add_mul]; omega

lemma edge {t} (h : Stats (J.kid t) q a b p) :
    Stats J q (q*J.dx t + a) (q*J.dy t + b) (q*log (J.pay t) + p) := by
  induction h with
  | index hi q =>
    have hd := Stats.index (J.kid_sub t hi) q
    rwa [(J.steps t hi).1,(J.steps t hi).2,
      ← J.pay_c t hi, Nat.cast_mul,
      log_mul (by exact_mod_cast (J.pay_pos t).ne')
        (by exact_mod_cast ((J.kid t).c_pos hi).ne'),
      mul_add,mul_add,mul_add] at hd
  | add _ _ ih ih' =>
    rw [Nat.cast_add]
    convert ih.add ih' using 1 <;> ring

lemma price (h : Stats J q a b p) (X Y : ℝ) :
    p + a*X + b*Y ≤ q*J.reserve X Y := by
  induction h with
  | index hi q =>
    have hc := J.reserve_ge X Y hi
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  | add => rw [Nat.cast_add,Nat.cast_add,Nat.cast_add]; linarith

/-- Send a share to a leaf attaining the reserve. -/
lemma land (J : Node n) (q) (A B : ℝ) :
    ∃ a b p, Stats J q a b p ∧ p + a*A + b*B = q*J.reserve A B := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' J.nonempty (J.weight A B)
  refine ⟨_,_,_,.index hi q,?_⟩
  rw [Node.reserve,e,Node.weight,Nat.cast_mul,Nat.cast_mul]
  ring

/-- Entropy bound; uses exactly the binomial estimate at the mean index
via log-sum-exp (with endpoint limits). -/
lemma entropy (h : Stats (Node.top n) q a b p) {Q : ℝ} (hQ : 0 < Q)
    (e : Q = q*n) :
    p ≤ Q * binEntropy (a/Q) := by
  have add := h.size
  rw [Node.dia_top] at add
  have c : 1 - a/Q = b/Q := by
    rw [one_sub_div hQ.ne']; congr 1
    linarith [show (a:ℝ)+b = q*n by exact_mod_cast add]
  rw [mul_comm, ← div_le_iff₀ hQ]
  refine le_entropy (by positivity) (by rw [c]; positivity) fun X Y => ?_
  rw [c, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
    div_le_iff₀ hQ, e, mul_comm (lse ..),mul_assoc]
  exact (h.price X Y).trans (mul_le_mul_of_nonneg_left
    (Node.reserve_global X Y n) (by positivity))

lemma on (h : Stats (Node.top n) q a b p) {Q : ℝ} (hQ : 0 < Q) (e : Q = q*n)
    (J : Bend) (ha : Q * J.a ≤ a) (hb : Q * J.b ≤ b) :
    p ≤ Q * J.h₂ := by
  have add := h.size
  rw [Node.dia_top] at add
  have : (a:ℝ)+b = q*n := by exact_mod_cast add
  refine (h.entropy hQ e).trans (mul_le_mul_of_nonneg_left (J.entropy_le ⟨?_,?_⟩) hQ.le)
  · rw [le_div_iff₀ hQ]; linarith
  · rw [div_le_iff₀ hQ]; linarith

end Stats
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
